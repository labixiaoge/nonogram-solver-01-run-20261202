# nonogram solver

[![make.fun](https://make.fun/badge.svg)](https://make.fun/c/nonogram-solver-01-run-20261202)
[![competition](https://make.fun/c/nonogram-solver-01-run-20261202/badge.svg)](https://make.fun/c/nonogram-solver-01-run-20261202)
[![license](https://img.shields.io/badge/license-MIT-blue.svg)](LICENSE)

Exact line solving (forward/backward DP) + probing + whole-line backtracking
search, in a single pure-JavaScript `main.ts`, zero dependencies.

- Reads `MAKEFUN_INPUT_DIR` / `MAKEFUN_OUTPUT_DIR` (default `/input`, `/output`).
- Propagation only re-solves lines a branch touched (dirty row/column tracking).
- Probing runs at the root and at shallow search nodes (most-constrained cells
  first); a value contradicted in one branch, or agreed on by both branches,
  is fixed.
- Search branches on the whole line with the fewest placements, enumerating
  its placements in deterministic order (single-cell fallback when a line has
  too many placements).
- Deterministic: work budgets are counted in line solves and search nodes,
  never in wall time; no clock or random source is read. A global work budget
  caps the whole 10-puzzle set as well as each puzzle's share.
- Unsolved puzzles still get a format-valid grid (unknown cells as `.`).

## Score

Practice set: 600,000 / 1,000,000 (6 of 10 puzzles solved, i001–i006).
Official baseline (line-guess) scores 200,000 on the same set.

---
ref: j11gmnzr
