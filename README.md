[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/zhongjunq/nonogram-solver-01-run-20261202-bot/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/zhongjunq/nonogram-solver-01-run-20261202-bot/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

# Nonogram Solver

A complete nonogram (paint-by-numbers) solver written from scratch in
dependency-free TypeScript for Node 22. It answers a whole set of 10 puzzles
in one run, well inside the 60-second wall budget.

## How it works

1. **Exact line solving.** Each row and column is solved exactly with a
   forward/backward dynamic program over block placements: a cell is fixed
   filled only if it is filled in *every* placement consistent with the
   clues and the cells already known, and fixed empty only if it is empty
   in every such placement. This is the full intersection of all
   consistent placements, not a heuristic.
2. **Propagation.** Rows and columns are re-solved through a work queue
   whenever a crossing cell changes, until the grid reaches a fixpoint.
3. **Probing + backtracking.** The practice puzzles are built so line
   solving alone cannot finish them. When propagation stalls, the solver
   picks the most constrained line (fewest unknown cells), and within it
   the cell whose share of consistent placements is most skewed toward
   filled or toward empty, tries that majority value first, propagates,
   and backtracks on contradiction — a complete depth-first search, so it
   always finds a clue-satisfying grid when one exists. Probing turns
   guesses into deductions where possible: a value that contradicts
   under propagation forces the other value without branching.
   Propagation after a probe re-solves only the two lines through the
   probed cell, since the rest of the grid is already at a fixpoint.

## Determinism

The search budget is counted in line solves, never in wall-clock time,
and the program reads no clock, random source, or environment value that
could change its output. Two runs on the same set produce byte-identical
answers. The per-puzzle budget scales with puzzle size only
(`20000 + 12 * width * height` line solves). If a puzzle ever exhausts
its budget, the solver still writes a format-valid grid (unknown cells
as `.`), so the instance stays answered.

## Running it

```sh
node main.ts
```

It reads each instance from `$MAKEFUN_INPUT_DIR/<id>/puzzle.txt`
(default `/input`) and writes `$MAKEFUN_OUTPUT_DIR/<id>/solution.txt`
(default `/output`), one line per row, `#` filled and `.` empty.

Local check against the practice set (from the kit directory):

```sh
node cli/makefun.mjs grade-local --kit . --bot <this repo> --driver process
```

## Layout

- `main.ts` — the whole solver (Node 22, erasable TypeScript, no
  dependencies, Node built-ins only)
- `LICENSE` — MIT
