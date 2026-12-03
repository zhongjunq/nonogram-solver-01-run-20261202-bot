// Nonogram solver: exact line solving + constraint propagation + depth-first probing.
//
// Method
// ------
// Each row and column is solved exactly: given its clues and the cells already
// known, a forward/backward dynamic program over block placements works out
// which cells are filled in every consistent placement and which are empty in
// every consistent placement, and fixes exactly those cells. Rows and columns
// are re-solved whenever a crossing cell changes, until nothing moves.
// Practice puzzles are built so line solving alone cannot finish them, so when
// propagation stalls the solver probes: it picks the most constrained line
// (fewest unknown cells), and within it the cell whose share of consistent
// placements is most skewed toward filled or toward empty, tries that
// majority value first, propagates, and backtracks on contradiction. A
// probed value that contradicts is a deduction: the other value is forced
// without branching. Every puzzle has at least one solution and any
// clue-satisfying grid scores, so the first grid the search completes wins.
// Propagation after a probe re-solves only the two lines through the
// probed cell, since the rest of the grid is already at a fixpoint.
//
// Determinism
// -----------
// The search budget is counted in line solves, never in wall-clock time, and
// no clock, random source, or environment value influences the output, so two
// runs on the same set produce byte-identical answers. The per-puzzle budget
// scales with puzzle size only: 20000 + 12 * width * height line solves.
// If a puzzle ever exhausts its budget, the solver still writes a
// format-valid grid (unknown cells as '.'), so the instance stays answered.
//
// Usage: node main.ts  (reads MAKEFUN_INPUT_DIR, writes MAKEFUN_OUTPUT_DIR;
// defaults /input and /output). Node 22, no dependencies, built-ins only.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const IN_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const UNKNOWN = -1;
const EMPTY = 0;
const FILLED = 1;

interface Puzzle {
  w: number;
  h: number;
  rowClues: number[][];
  colClues: number[][];
}

function parseClue(text: string): number[] {
  const t = text.trim();
  if (t === '' || t === '0') return [];
  return t.split(/\s+/).map((x) => Number(x));
}

function parsePuzzle(text: string): Puzzle {
  const lines = text.split('\n');
  const head = lines[0].trim().split(/\s+/);
  const w = Number(head[0]);
  const h = Number(head[1]);
  const rowClues: number[][] = [];
  for (let r = 0; r < h; r++) rowClues.push(parseClue(lines[1 + r] ?? ''));
  const colClues: number[][] = [];
  for (let c = 0; c < w; c++) colClues.push(parseClue(lines[1 + h + c] ?? ''));
  return { w, h, rowClues, colClues };
}

// ---------------------------------------------------------------------------
// Exact line solver.
//
// solveLine(n, clues, line) fixes every cell of `line` (length n, entries
// UNKNOWN/EMPTY/FILLED) that takes the same value in all placements of the
// clues consistent with the known cells. Returns -1 on contradiction (no
// placement fits), 0 when nothing changed, 1 when cells were fixed.
//
// The forward table f[i][j] says whether the first i blocks fit inside the
// first j cells; the backward table b[i][j] says whether blocks i..k-1 fit
// inside cells j..n-1. A cell can be filled iff some block can cover it with
// a feasible prefix before it and suffix after it; it can be empty iff some
// split of the blocks puts none of them over it. Both tables are O(k*n).
// ---------------------------------------------------------------------------
class LineSolver {
  private f: Uint8Array = new Uint8Array(0);
  private b: Uint8Array = new Uint8Array(0);
  private fC: Float64Array = new Float64Array(0);
  private bC: Float64Array = new Float64Array(0);
  private emptyPref: Int32Array = new Int32Array(0);
  private canFill: Uint8Array = new Uint8Array(0);
  private canEmpty: Uint8Array = new Uint8Array(0);

  private ensure(n: number, k: number): void {
    const cells = (k + 1) * (n + 1);
    if (this.f.length < cells) {
      this.f = new Uint8Array(cells);
      this.b = new Uint8Array(cells);
      this.fC = new Float64Array(cells);
      this.bC = new Float64Array(cells);
    }
    if (this.emptyPref.length < n + 1) this.emptyPref = new Int32Array(n + 1);
    if (this.canFill.length < n) {
      this.canFill = new Uint8Array(n);
      this.canEmpty = new Uint8Array(n);
    }
  }

  solveLine(n: number, clues: number[], line: Int8Array): number {
    const k = clues.length;
    if (k === 0) {
      let changed = 0;
      for (let p = 0; p < n; p++) {
        if (line[p] === FILLED) return -1;
        if (line[p] === UNKNOWN) {
          line[p] = EMPTY;
          changed = 1;
        }
      }
      return changed;
    }
    this.ensure(n, k);
    const stride = n + 1;
    const f = this.f;
    const b = this.b;
    const emptyPref = this.emptyPref;

    emptyPref[0] = 0;
    for (let j = 0; j < n; j++) {
      emptyPref[j + 1] = emptyPref[j] + (line[j] === EMPTY ? 1 : 0);
    }

    // Forward: f[i][j] = first i blocks fit in cells [0, j).
    f[0] = 1;
    for (let j = 1; j <= n; j++) {
      f[j] = f[j - 1] === 1 && line[j - 1] !== FILLED ? 1 : 0;
    }
    for (let i = 1; i <= k; i++) {
      const c = clues[i - 1];
      const row = i * stride;
      const prev = (i - 1) * stride;
      f[row] = 0;
      for (let j = 1; j <= n; j++) {
        let v = 0;
        if (f[row + j - 1] === 1 && line[j - 1] !== FILLED) {
          v = 1; // cell j-1 stays empty, blocks placed earlier
        } else if (j >= c) {
          const s = j - c; // block i-1 occupies [s, j)
          if (emptyPref[j] - emptyPref[s] === 0) {
            if (s === 0) {
              if (f[prev] === 1) v = 1;
            } else if (line[s - 1] !== FILLED && f[prev + s - 1] === 1) {
              v = 1; // cell s-1 is the gap before the block
            }
          }
        }
        f[row + j] = v;
      }
    }
    if (f[k * stride + n] !== 1) return -1;

    // Backward: b[i][j] = blocks i..k-1 fit in cells [j, n).
    const brow = k * stride;
    b[brow + n] = 1;
    for (let j = n - 1; j >= 0; j--) {
      b[brow + j] = b[brow + j + 1] === 1 && line[j] !== FILLED ? 1 : 0;
    }
    for (let i = k - 1; i >= 0; i--) {
      const c = clues[i];
      const row = i * stride;
      const next = (i + 1) * stride;
      b[row + n] = 0;
      for (let j = n - 1; j >= 0; j--) {
        let v = 0;
        if (b[row + j + 1] === 1 && line[j] !== FILLED) {
          v = 1; // cell j stays empty, blocks placed later
        } else if (j + c <= n) {
          if (emptyPref[j + c] - emptyPref[j] === 0) {
            if (j + c === n) {
              if (b[next + n] === 1) v = 1;
            } else if (line[j + c] !== FILLED && b[next + j + c + 1] === 1) {
              v = 1; // cell j+c is the gap after the block
            }
          }
        }
        b[row + j] = v;
      }
    }

    // canEmpty[p]: some placement leaves cell p empty.
    const canEmpty = this.canEmpty;
    canEmpty.fill(0);
    for (let i = 0; i <= k; i++) {
      const frow = i * stride;
      const brow2 = i * stride;
      for (let p = 0; p < n; p++) {
        if (line[p] !== FILLED && f[frow + p] === 1 && b[brow2 + p + 1] === 1) {
          canEmpty[p] = 1;
        }
      }
    }

    // canFill[p]: some block can cover cell p with feasible prefix/suffix.
    const canFill = this.canFill;
    canFill.fill(0);
    for (let i = 0; i < k; i++) {
      const c = clues[i];
      const frow = i * stride;
      const brow2 = (i + 1) * stride;
      for (let s = 0; s + c <= n; s++) {
        let pre = 0;
        if (s === 0) {
          pre = f[frow] === 1 ? 1 : 0;
        } else if (line[s - 1] !== FILLED && f[frow + s - 1] === 1) {
          pre = 1;
        }
        if (pre === 0) continue;
        if (emptyPref[s + c] - emptyPref[s] !== 0) continue;
        let suf = 0;
        if (s + c === n) {
          suf = b[brow2 + n] === 1 ? 1 : 0;
        } else if (line[s + c] !== FILLED && b[brow2 + s + c + 1] === 1) {
          suf = 1;
        }
        if (suf === 0) continue;
        for (let p = s; p < s + c; p++) canFill[p] = 1;
      }
    }

    let changed = 0;
    for (let p = 0; p < n; p++) {
      const cf = canFill[p] === 1;
      const ce = canEmpty[p] === 1;
      if (!cf && !ce) return -1;
      if (line[p] === UNKNOWN) {
        if (cf && !ce) {
          line[p] = FILLED;
          changed = 1;
        } else if (ce && !cf) {
          line[p] = EMPTY;
          changed = 1;
        }
      } else if (line[p] === FILLED && !cf) {
        return -1;
      } else if (line[p] === EMPTY && !ce) {
        return -1;
      }
    }
    return changed;
  }

  // Placement statistics for probing: frac[p] becomes the fraction of the
  // line's consistent placements in which cell p is filled (0..1; 0 or 1 for
  // already known cells). Returns the total number of consistent placements
  // (0 when the line is contradictory). Counts use the same recurrences as
  // solveLine, but accumulate placement counts instead of booleans; the two
  // cases of each recurrence are disjoint (the last cell empty vs. filled by
  // the block ending there), so counts add without double counting.
  placementFractions(n: number, clues: number[], line: Int8Array, frac: Float64Array): number {
    const k = clues.length;
    if (k === 0) {
      for (let p = 0; p < n; p++) frac[p] = 0;
      return 1;
    }
    this.ensure(n, k);
    const stride = n + 1;
    const fC = this.fC;
    const bC = this.bC;
    const emptyPref = this.emptyPref;

    emptyPref[0] = 0;
    for (let j = 0; j < n; j++) {
      emptyPref[j + 1] = emptyPref[j] + (line[j] === EMPTY ? 1 : 0);
    }

    fC[0] = 1;
    for (let j = 1; j <= n; j++) {
      fC[j] = line[j - 1] !== FILLED ? fC[j - 1] : 0;
    }
    for (let i = 1; i <= k; i++) {
      const c = clues[i - 1];
      const row = i * stride;
      const prev = (i - 1) * stride;
      fC[row] = 0;
      for (let j = 1; j <= n; j++) {
        let v = line[j - 1] !== FILLED ? fC[row + j - 1] : 0;
        if (j >= c) {
          const s = j - c;
          if (emptyPref[j] - emptyPref[s] === 0) {
            if (s === 0) {
              v += fC[prev];
            } else if (line[s - 1] !== FILLED) {
              v += fC[prev + s - 1];
            }
          }
        }
        fC[row + j] = v;
      }
    }
    const total = fC[k * stride + n];
    if (total === 0) return 0;

    const brow = k * stride;
    bC[brow + n] = 1;
    for (let j = n - 1; j >= 0; j--) {
      bC[brow + j] = line[j] !== FILLED ? bC[brow + j + 1] : 0;
    }
    for (let i = k - 1; i >= 0; i--) {
      const c = clues[i];
      const row = i * stride;
      const next = (i + 1) * stride;
      bC[row + n] = 0;
      for (let j = n - 1; j >= 0; j--) {
        let v = line[j] !== FILLED ? bC[row + j + 1] : 0;
        if (j + c <= n && emptyPref[j + c] - emptyPref[j] === 0) {
          if (j + c === n) {
            v += bC[next + n];
          } else if (line[j + c] !== FILLED) {
            v += bC[next + j + c + 1];
          }
        }
        bC[row + j] = v;
      }
    }

    frac.fill(0);
    for (let i = 0; i < k; i++) {
      const c = clues[i];
      const frow = i * stride;
      const brow2 = (i + 1) * stride;
      for (let s = 0; s + c <= n; s++) {
        let pre = 0;
        if (s === 0) {
          pre = fC[frow];
        } else if (line[s - 1] !== FILLED) {
          pre = fC[frow + s - 1];
        }
        if (pre === 0) continue;
        if (emptyPref[s + c] - emptyPref[s] !== 0) continue;
        let suf = 0;
        if (s + c === n) {
          suf = bC[brow2 + n];
        } else if (line[s + c] !== FILLED) {
          suf = bC[brow2 + s + c + 1];
        }
        if (suf === 0) continue;
        const ways = pre * suf;
        for (let p = s; p < s + c; p++) frac[p] += ways;
      }
    }
    for (let p = 0; p < n; p++) frac[p] /= total;
    return total;
  }
}

// ---------------------------------------------------------------------------
// Whole-puzzle solver: propagation queue + DFS probing.
// ---------------------------------------------------------------------------
const PROP_OK = 0;
const PROP_PROGRESS = 1;
const PROP_CONTRADICTION = -1;
const PROP_OVER_BUDGET = -2;

class Solver {
  private puzzle: Puzzle;
  private grid: Int8Array;
  private work = 0;
  private workLimit: number;
  private overBudget = false;
  private lineSolver = new LineSolver();
  private lineBuf: Int8Array;
  private fracBuf: Float64Array;
  private probeValue = FILLED;

  constructor(puzzle: Puzzle) {
    this.puzzle = puzzle;
    this.grid = new Int8Array(puzzle.w * puzzle.h).fill(UNKNOWN);
    this.workLimit = 20000 + 12 * puzzle.w * puzzle.h;
    this.lineBuf = new Int8Array(Math.max(puzzle.w, puzzle.h));
    this.fracBuf = new Float64Array(Math.max(puzzle.w, puzzle.h));
  }

  get solvedGrid(): Int8Array {
    return this.grid;
  }

  get budgetExceeded(): boolean {
    return this.overBudget;
  }

  // Propagate until fixpoint. Returns PROP_OK, PROP_CONTRADICTION, or
  // PROP_OVER_BUDGET (grid stays a consistent partial assignment).
  // seedRow/seedCol name the single cell that just changed (its row and
  // column seed the queue); -1/-1 seeds every line, for the first pass on a
  // fresh grid. After a probe the grid is already at a fixpoint apart from
  // that one cell, so seeding only its two lines avoids re-solving lines
  // that cannot have gained new information.
  private propagate(seedRow: number, seedCol: number): number {
    const { w, h, rowClues, colClues } = this.puzzle;
    const total = w + h;
    const queue: number[] = [];
    const inQueue = new Uint8Array(total);
    const seed = (id: number): void => {
      if (inQueue[id] === 0) {
        queue.push(id);
        inQueue[id] = 1;
      }
    };
    if (seedRow < 0) {
      for (let r = 0; r < h; r++) seed(r);
      for (let c = 0; c < w; c++) seed(h + c);
    } else {
      seed(seedRow);
      seed(h + seedCol);
    }
    let head = 0;
    while (head < queue.length) {
      const id = queue[head];
      head++;
      inQueue[id] = 0;
      const line = this.lineBuf;
      let changed: number;
      if (id < h) {
        const base = id * w;
        for (let c = 0; c < w; c++) line[c] = this.grid[base + c];
        changed = this.lineSolver.solveLine(w, rowClues[id], line);
        if (changed === -1) return PROP_CONTRADICTION;
        if (changed === 1) {
          for (let c = 0; c < w; c++) {
            if (this.grid[base + c] !== line[c]) {
              this.grid[base + c] = line[c];
              const cid = h + c;
              if (inQueue[cid] === 0) {
                queue.push(cid);
                inQueue[cid] = 1;
              }
            }
          }
        }
      } else {
        const c = id - h;
        for (let r = 0; r < h; r++) line[r] = this.grid[r * w + c];
        changed = this.lineSolver.solveLine(h, colClues[c], line);
        if (changed === -1) return PROP_CONTRADICTION;
        if (changed === 1) {
          for (let r = 0; r < h; r++) {
            if (this.grid[r * w + c] !== line[r]) {
              this.grid[r * w + c] = line[r];
              if (inQueue[r] === 0) {
                queue.push(r);
                inQueue[r] = 1;
              }
            }
          }
        }
      }
      this.work++;
      if (this.work > this.workLimit) {
        this.overBudget = true;
        return PROP_OVER_BUDGET;
      }
    }
    return PROP_OK;
  }

  // Pick a probe cell: the row/column with the fewest unknown cells, and
  // within it the unknown cell whose placement fraction is most skewed
  // (closest to certainly filled or certainly empty). Sets probeValue to
  // the majority value, so the search tries the likelier value first.
  // Returns -1 when the grid is complete.
  private pickProbe(): number {
    const { w, h, rowClues, colClues } = this.puzzle;
    let bestLine = -1; // < h: row, >= h: column (id - h)
    let bestCount = Infinity;
    for (let r = 0; r < h; r++) {
      let cnt = 0;
      const base = r * w;
      for (let c = 0; c < w; c++) {
        if (this.grid[base + c] === UNKNOWN) cnt++;
      }
      if (cnt > 0 && cnt < bestCount) {
        bestCount = cnt;
        bestLine = r;
      }
    }
    for (let c = 0; c < w; c++) {
      let cnt = 0;
      for (let r = 0; r < h; r++) {
        if (this.grid[r * w + c] === UNKNOWN) cnt++;
      }
      if (cnt > 0 && cnt < bestCount) {
        bestCount = cnt;
        bestLine = h + c;
      }
    }
    if (bestLine < 0) return -1;
    const line = this.lineBuf;
    const frac = this.fracBuf;
    let n: number;
    let clues: number[];
    let base: number;
    let step: number;
    if (bestLine < h) {
      n = w;
      clues = rowClues[bestLine];
      base = bestLine * w;
      step = 1;
    } else {
      const c = bestLine - h;
      n = h;
      clues = colClues[c];
      base = c;
      step = w;
    }
    for (let p = 0; p < n; p++) line[p] = this.grid[base + p * step];
    const total = this.lineSolver.placementFractions(n, clues, line, frac);
    let bestCell = -1;
    let bestSkew = -1;
    let bestFrac = 0.5;
    for (let p = 0; p < n; p++) {
      if (line[p] !== UNKNOWN) continue;
      const f = total === 0 ? 0.5 : frac[p];
      const skew = Math.abs(f - 0.5);
      if (skew > bestSkew) {
        bestSkew = skew;
        bestCell = base + p * step;
        bestFrac = f;
      }
    }
    if (bestCell < 0) return -1;
    this.probeValue = bestFrac >= 0.5 ? FILLED : EMPTY;
    return bestCell;
  }

  // Probe one cell: try each of its two values with propagation. A value
  // that contradicts is impossible, so the other value is forced and the
  // grid is propagated with it. Returns PROP_PROGRESS when a value was
  // forced, PROP_OK when both values stay viable (no deduction),
  // PROP_CONTRADICTION when the node is dead, PROP_OVER_BUDGET when the
  // work budget ran out. The minority value (the one pickProbe did not
  // favour) is tried first: it is the likelier to contradict.
  private probeCell(cell: number, row: number, col: number): number {
    const minority = this.probeValue === FILLED ? EMPTY : FILLED;
    const majority = this.probeValue;
    const values = [minority, majority];
    for (let vi = 0; vi < values.length; vi++) {
      const v = values[vi];
      const saved = this.grid.slice();
      this.grid[cell] = v;
      const st = this.propagate(row, col);
      this.grid.set(saved);
      if (st === PROP_OVER_BUDGET) return PROP_OVER_BUDGET;
      if (st === PROP_CONTRADICTION) {
        const other = v === FILLED ? EMPTY : FILLED;
        this.grid[cell] = other;
        const st2 = this.propagate(row, col);
        if (st2 === PROP_CONTRADICTION) return PROP_CONTRADICTION;
        if (st2 === PROP_OVER_BUDGET) return PROP_OVER_BUDGET;
        return PROP_PROGRESS;
      }
    }
    return PROP_OK;
  }

  private search(seedRow: number, seedCol: number): boolean {
    const st = this.propagate(seedRow, seedCol);
    if (st === PROP_CONTRADICTION) return false;
    if (st === PROP_OVER_BUDGET) return false;
    for (;;) {
      const cell = this.pickProbe();
      if (cell < 0) return true; // complete: every line verified consistent
      const row = Math.floor(cell / this.puzzle.w);
      const col = cell % this.puzzle.w;
      // Probe first: a contradicted value becomes a forced deduction, no
      // branching needed for it. Cells are probed in skew order (pickProbe
      // returns the most skewed) until one yields no deduction; only then
      // branch on it, majority value first.
      const forced = this.probeCell(cell, row, col);
      if (forced === PROP_CONTRADICTION) return false;
      if (forced === PROP_OVER_BUDGET) return false;
      if (forced === PROP_PROGRESS) continue;
      // Branch on the picked cell, majority value first. Capture the
      // branched value in a local: pickProbe sets probeValue as a side
      // effect, and the recursive search below calls pickProbe again, so
      // reading probeValue after the recursion would give the wrong
      // (clobbered) value for the second branch.
      const firstValue = this.probeValue;
      const saved = this.grid.slice();
      this.grid[cell] = firstValue;
      if (this.search(row, col)) return true;
      if (this.overBudget) {
        this.grid.set(saved);
        return false;
      }
      this.grid.set(saved);
      this.grid[cell] = firstValue === FILLED ? EMPTY : FILLED;
      if (this.search(row, col)) return true;
      this.grid.set(saved);
      return false;
    }
  }

  solve(): void {
    this.search(-1, -1);
  }
}

// ---------------------------------------------------------------------------
// Driver: one run answers every instance in the input directory.
// ---------------------------------------------------------------------------
function renderSolution(puzzle: Puzzle, grid: Int8Array): string {
  const { w, h } = puzzle;
  const rows: string[] = [];
  for (let r = 0; r < h; r++) {
    let line = '';
    const base = r * w;
    for (let c = 0; c < w; c++) {
      line += grid[base + c] === FILLED ? '#' : '.';
    }
    rows.push(line);
  }
  return rows.join('\n') + '\n';
}

function main(): void {
  const ids = readdirSync(IN_DIR).sort();
  for (const id of ids) {
    const puzzle = parsePuzzle(readFileSync(join(IN_DIR, id, 'puzzle.txt'), 'utf8'));
    const solver = new Solver(puzzle);
    solver.solve();
    mkdirSync(join(OUT_DIR, id), { recursive: true });
    writeFileSync(join(OUT_DIR, id, 'solution.txt'), renderSolution(puzzle, solver.solvedGrid));
  }
}

main();
