// Nonogram solver: exact line solving (forward/backward DP) + probing +
// whole-line backtracking search. Pure JavaScript, zero dependencies, fully
// deterministic: every budget is counted in line solves / search nodes, never
// in wall time, and no clock or random source is read anywhere.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// ---------------------------------------------------------------------------
// Puzzle input / output
// ---------------------------------------------------------------------------

function parsePuzzle(text) {
  const lines = text.split('\n');
  const head = lines[0].trim().split(/\s+/);
  const width = Number(head[0]);
  const height = Number(head[1]);
  const rows = [];
  const cols = [];
  for (let y = 0; y < height; y++) {
    const s = (lines[1 + y] ?? '').trim();
    rows.push(s === '' || s === '0' ? [] : s.split(/\s+/).map(Number));
  }
  for (let x = 0; x < width; x++) {
    const s = (lines[1 + height + x] ?? '').trim();
    cols.push(s === '' || s === '0' ? [] : s.split(/\s+/).map(Number));
  }
  return { width, height, rows, cols };
}

function gridText(puzzle, grid) {
  const { width: W, height: H } = puzzle;
  const out = [];
  for (let y = 0; y < H; y++) {
    let row = '';
    for (let x = 0; x < W; x++) row += grid[y * W + x] === FILLED ? '#' : '.';
    out.push(row);
  }
  return out.join('\n') + '\n';
}

// ---------------------------------------------------------------------------
// Exact line solving.
//
// For one line (clue = block lengths, cells = UNKNOWN/FILLED/EMPTY):
//   pref[j][i] = first j blocks fit inside the first i cells.
//   suff[j][i] = blocks j..k-1 fit inside cells [i, n).
// A cell can be FILLED iff some block covers it in a placement compatible
// with pref/suff; it can be EMPTY iff some placement leaves it empty.
// Forced cells are written into `forced` (0 = not forced). Returns false
// when no placement is compatible (contradiction).
// ---------------------------------------------------------------------------

// Scratch buffers reused across line solves (never re-entrant): allocation
// is the dominant cost of a line solve, so buffers live at module level.
const LS = {
  fillBad: new Int32Array(256),
  emptyBad: new Int32Array(256),
  pref: new Uint8Array(64 * 256),
  suff: new Uint8Array(64 * 256),
  goodPref: new Int32Array(256),
  canFillArr: new Uint8Array(256),
  cnt: new Int32Array(64 * 256),
};
function ensureLS(n, k) {
  if (LS.fillBad.length < n + 1) {
    const nn = n + 64;
    LS.fillBad = new Int32Array(nn);
    LS.emptyBad = new Int32Array(nn);
    LS.goodPref = new Int32Array(nn);
    LS.canFillArr = new Uint8Array(nn);
  }
  if (LS.pref.length < (k + 1) * (n + 1)) {
    const size = (k + 64) * (n + 64);
    LS.pref = new Uint8Array(size);
    LS.suff = new Uint8Array(size);
    LS.cnt = new Int32Array(size);
  }
}

function lineSolve(clue, cells, forced, counter) {
  counter.lineSolves++;
  const n = cells.length;
  const k = clue.length;
  ensureLS(n, k);
  const { fillBad, emptyBad, pref, suff, goodPref, canFillArr } = LS;
  // Prefix sums over "cannot be filled" / "cannot be empty" for O(1) range tests.
  fillBad[0] = 0;
  emptyBad[0] = 0;
  for (let i = 0; i < n; i++) {
    fillBad[i + 1] = fillBad[i] + (cells[i] === EMPTY ? 1 : 0);
    emptyBad[i + 1] = emptyBad[i] + (cells[i] === FILLED ? 1 : 0);
  }
  const fitsFilled = (a, b) => fillBad[b] - fillBad[a] === 0;
  const canEmptyAt = (i) => cells[i] !== FILLED;

  // pref[j * (n + 1) + i]: first j blocks fit inside the first i cells.
  const W = n + 1;
  pref[0] = 1;
  for (let i = 1; i <= n; i++) pref[i] = canEmptyAt(i - 1) && pref[i - 1] ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const b = clue[j - 1];
    const row = j * W;
    const prev = (j - 1) * W;
    for (let i = 0; i <= n; i++) {
      let ok = 0;
      if (i > 0 && canEmptyAt(i - 1) && pref[row + i - 1]) ok = 1;
      if (!ok && i >= b && fitsFilled(i - b, i)) {
        if (i - b === 0) {
          if (j - 1 === 0) ok = 1;
        } else if (canEmptyAt(i - b - 1) && pref[prev + i - b - 1]) {
          ok = 1;
        }
      }
      pref[row + i] = ok;
    }
  }
  if (!pref[k * W + n]) return false;

  // suff[j * (n + 1) + i]: blocks j..k-1 fit inside cells [i, n).
  suff[k * W + n] = 1;
  for (let i = n - 1; i >= 0; i--) {
    suff[k * W + i] = canEmptyAt(i) && suff[k * W + i + 1] ? 1 : 0;
  }
  for (let j = k - 1; j >= 0; j--) {
    const b = clue[j];
    const row = j * W;
    const next = (j + 1) * W;
    for (let i = n; i >= 0; i--) {
      let ok = 0;
      if (i < n && canEmptyAt(i) && suff[row + i + 1]) ok = 1;
      if (!ok && i + b <= n && fitsFilled(i, i + b)) {
        if (i + b === n) {
          if (j + 1 === k) ok = 1;
        } else if (canEmptyAt(i + b) && suff[next + i + b + 1]) {
          ok = 1;
        }
      }
      suff[row + i] = ok;
    }
  }

  // A cell can be FILLED iff some block covers it in a compatible placement.
  // Per block, good starts (pref- and suff-compatible) are prefix-summed, so
  // each cell's test is O(1) instead of scanning starts per cell.
  canFillArr.fill(0, 0, n);
  for (let j = 0; j < k; j++) {
    const b = clue[j];
    goodPref[0] = 0;
    for (let s = 0; s <= n - b; s++) {
      const preOk = s === 0 ? j === 0 : canEmptyAt(s - 1) && pref[j * W + s - 1];
      const sufOk =
        s + b === n ? j + 1 === k : canEmptyAt(s + b) && suff[(j + 1) * W + s + b + 1];
      goodPref[s + 1] =
        goodPref[s] + (preOk && sufOk && fitsFilled(s, s + b) ? 1 : 0);
    }
    for (let p = 0; p < n; p++) {
      if (canFillArr[p]) continue;
      const lo = Math.max(0, p - b + 1);
      const hi = Math.min(p, n - b);
      if (hi >= lo && goodPref[hi + 1] - goodPref[lo] > 0) canFillArr[p] = 1;
    }
  }
  for (let p = 0; p < n; p++) {
    let canEmpty = false;
    if (canEmptyAt(p)) {
      for (let j = 0; j <= k; j++) {
        if (pref[j * W + p] && suff[j * W + p + 1]) {
          canEmpty = true;
          break;
        }
      }
    }
    const canFill = canFillArr[p] === 1;
    if (!canFill && !canEmpty) return false; // should not happen when pref[k][n]
    forced[p] = canFill && !canEmpty ? FILLED : !canFill && canEmpty ? EMPTY : UNKNOWN;
  }
  return true;
}

// Count placements of a line, capped at cap + 1 (so "cap + 1" means "> cap").
function countPlacements(clue, cells, cap) {
  const n = cells.length;
  const k = clue.length;
  ensureLS(n, k);
  const W = n + 1;
  const cnt = LS.cnt;
  const canEmptyAt = (i) => cells[i] !== FILLED;
  const fillBad = LS.fillBad;
  fillBad[0] = 0;
  for (let i = 0; i < n; i++) fillBad[i + 1] = fillBad[i] + (cells[i] === EMPTY ? 1 : 0);
  cnt[0] = 1;
  for (let i = 1; i <= n; i++) cnt[i] = canEmptyAt(i - 1) ? cnt[i - 1] : 0;
  const add = (a, b) => {
    const s = a + b;
    return s > cap ? cap + 1 : s;
  };
  for (let j = 1; j <= k; j++) {
    const b = clue[j - 1];
    const row = j * W;
    const prev = (j - 1) * W;
    for (let i = 0; i <= n; i++) {
      let v = 0;
      if (i > 0 && canEmptyAt(i - 1)) v = add(v, cnt[row + i - 1]);
      if (i >= b && fillBad[i] - fillBad[i - b] === 0) {
        if (i - b === 0) {
          if (j - 1 === 0) v = add(v, 1);
        } else if (canEmptyAt(i - b - 1)) {
          v = add(v, cnt[prev + i - b - 1]);
        }
      }
      cnt[row + i] = v;
    }
  }
  return cnt[k * W + n];
}

// Enumerate all placements of a line as arrays of block start positions.
// Returns null when there are more than cap placements.
function enumPlacements(clue, cells, cap) {
  const n = cells.length;
  const k = clue.length;
  const out = [];
  const starts = new Array(k);
  // minLen[j] = cells needed for blocks j..k-1 (blocks + separators).
  const minLen = new Array(k + 1).fill(0);
  for (let j = k - 1; j >= 0; j--) minLen[j] = minLen[j + 1] + clue[j] + (j + 1 < k ? 1 : 0);
  const canFill = (i) => cells[i] !== EMPTY;
  const canEmptyAt = (i) => cells[i] !== FILLED;
  // fillPref: FILLED cells must all end up covered by a block.
  const fillPref = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) fillPref[i + 1] = fillPref[i] + (cells[i] === FILLED ? 1 : 0);
  let overflow = false;
  function rec(j, pos) {
    if (overflow) return;
    if (j === k) {
      // No FILLED cell may remain uncovered after the last block.
      if (fillPref[n] - fillPref[pos] > 0) return;
      out.push(starts.slice());
      if (out.length > cap) overflow = true;
      return;
    }
    const b = clue[j];
    for (let s = pos; s + b <= n && s + minLen[j] <= n; s++) {
      // A FILLED cell in [pos, s) can never be covered by this or any later
      // block (the gap only grows with s): prune the whole branch.
      if (fillPref[s] - fillPref[pos] > 0) break;
      if (s > 0 && !canEmptyAt(s - 1)) continue; // separator before the block
      let ok = true;
      for (let t = s; t < s + b; t++) {
        if (!canFill(t)) {
          ok = false;
          break;
        }
      }
      if (!ok) {
        // A forced-empty cell inside [s, s+b): a later start may skip it.
        continue;
      }
      if (s + b < n && j + 1 < k && !canEmptyAt(s + b)) {
        // separator after this block forced filled: try next start.
        continue;
      }
      starts[j] = s;
      rec(j + 1, s + b + 1);
      if (overflow) return;
    }
  }
  rec(0, 0);
  return overflow ? null : out;
}

// ---------------------------------------------------------------------------
// Constraint propagation over the whole grid.
// Returns 'solved' | 'stuck' | 'contradiction' | 'budget'.
// Only re-solves lines touched by a change (dirty row/column tracking).
// ---------------------------------------------------------------------------

function propagate(puzzle, grid, counter, seed) {
  const { width: W, height: H, rows, cols } = puzzle;
  const rowQ = [];
  const colQ = [];
  const rowInQ = new Uint8Array(H);
  const colInQ = new Uint8Array(W);
  if (seed) {
    // Caller guarantees the grid was at a fixpoint except for the seeded
    // cell/line: only its row and column need re-solving; the cascade marks
    // the rest dirty as cells change.
    if (seed.row >= 0) {
      rowQ.push(seed.row);
      rowInQ[seed.row] = 1;
    }
    if (seed.col >= 0) {
      colQ.push(seed.col);
      colInQ[seed.col] = 1;
    }
  } else {
    for (let y = 0; y < H; y++) {
      rowQ.push(y);
      rowInQ[y] = 1;
    }
    for (let x = 0; x < W; x++) {
      colQ.push(x);
      colInQ[x] = 1;
    }
  }
  const line = new Int8Array(Math.max(W, H));
  const forced = new Int8Array(Math.max(W, H));
  let unknowns = 0;
  for (let i = 0; i < W * H; i++) if (grid[i] === UNKNOWN) unknowns++;
  while (rowQ.length > 0 || colQ.length > 0) {
    if (counter.lineSolves > counter.limit) return 'budget';
    while (rowQ.length > 0) {
      const y = rowQ.pop();
      rowInQ[y] = 0;
      for (let x = 0; x < W; x++) line[x] = grid[y * W + x];
      if (!lineSolve(rows[y], line.subarray(0, W), forced.subarray(0, W), counter)) {
        return 'contradiction';
      }
      for (let x = 0; x < W; x++) {
        if (forced[x] !== UNKNOWN && grid[y * W + x] === UNKNOWN) {
          grid[y * W + x] = forced[x];
          unknowns--;
          if (!colInQ[x]) {
            colQ.push(x);
            colInQ[x] = 1;
          }
        }
      }
    }
    while (colQ.length > 0) {
      const x = colQ.pop();
      colInQ[x] = 0;
      for (let y = 0; y < H; y++) line[y] = grid[y * W + x];
      if (!lineSolve(cols[x], line.subarray(0, H), forced.subarray(0, H), counter)) {
        return 'contradiction';
      }
      for (let y = 0; y < H; y++) {
        if (forced[y] !== UNKNOWN && grid[y * W + x] === UNKNOWN) {
          grid[y * W + x] = forced[y];
          unknowns--;
          if (!rowInQ[y]) {
            rowQ.push(y);
            rowInQ[y] = 1;
          }
        }
      }
    }
  }
  return unknowns === 0 ? 'solved' : 'stuck';
}

// ---------------------------------------------------------------------------
// Probing: for unknown cells (most-constrained lines first), try both values
// with full propagation. A contradiction fixes the cell to the other value;
// a value agreed on by both branches is fixed as well. One round over at
// most `cellLimit` cells. Returns 'solved' | 'contradiction' | 'budget' |
// 'progress' | 'none'.
// ---------------------------------------------------------------------------

function probe(puzzle, grid, counter, cellLimit, onlyCells) {
  const { width: W, height: H } = puzzle;
  // Order cells by the unknown count of their row (ascending), then column.
  const rowUnknown = new Int32Array(H);
  const colUnknown = new Int32Array(W);
  let cells;
  if (onlyCells) {
    cells = onlyCells.filter((idx) => grid[idx] === UNKNOWN);
  } else {
    cells = [];
    for (let y = 0; y < H; y++) {
      for (let x = 0; x < W; x++) {
        if (grid[y * W + x] === UNKNOWN) {
          rowUnknown[y]++;
          colUnknown[x]++;
          cells.push(y * W + x);
        }
      }
    }
  }
  if (!onlyCells) {
    cells.sort((a, b) => {
      const d =
        rowUnknown[(a / W) | 0] + colUnknown[a % W] -
        (rowUnknown[(b / W) | 0] + colUnknown[b % W]);
      return d !== 0 ? d : a - b;
    });
  }
  let progress = false;
  const tried = Math.min(cellLimit, cells.length);
  for (let ci = 0; ci < tried; ci++) {
    const idx = cells[ci];
    if (grid[idx] !== UNKNOWN) continue;
    if (counter.lineSolves > counter.limit) return 'budget';
    const seed = { row: (idx / W) | 0, col: idx % W };
    let solvedBranch = null;
    const branchGrids = [];
    let contradictionCount = 0;
    let contradictionValue = UNKNOWN;
    for (const value of [FILLED, EMPTY]) {
      const copy = grid.slice();
      copy[idx] = value;
      const st = propagate(puzzle, copy, counter, seed);
      if (st === 'budget') return 'budget';
      if (st === 'contradiction') {
        contradictionCount++;
        contradictionValue = value;
      } else if (st === 'solved') {
        solvedBranch = copy;
      } else {
        branchGrids.push(copy);
      }
    }
    if (solvedBranch) {
      grid.set(solvedBranch);
      return 'solved';
    }
    if (contradictionCount === 1) {
      grid[idx] = contradictionValue === FILLED ? EMPTY : FILLED;
      progress = true;
      const st = propagate(puzzle, grid, counter, seed);
      if (st === 'solved') return 'solved';
      if (st === 'contradiction') return 'contradiction';
      if (st === 'budget') return 'budget';
      continue;
    }
    if (contradictionCount === 2) return 'contradiction';
    // Both branches stuck: fix every cell the two branches agree on.
    if (branchGrids.length === 2) {
      const a = branchGrids[0];
      const b = branchGrids[1];
      let changed = false;
      for (let i = 0; i < W * H; i++) {
        if (grid[i] === UNKNOWN && a[i] !== UNKNOWN && a[i] === b[i]) {
          grid[i] = a[i];
          changed = true;
        }
      }
      if (changed) {
        progress = true;
        // Many cells across many lines changed at once: full re-propagation.
        const st = propagate(puzzle, grid, counter);
        if (st === 'solved') return 'solved';
        if (st === 'contradiction') return 'contradiction';
        if (st === 'budget') return 'budget';
      }
    }
  }
  return progress ? 'progress' : 'none';
}

// ---------------------------------------------------------------------------
// Backtracking search: propagate, probe, then branch on the whole line with
// the fewest placements (> 1). Deterministic order throughout.
// ---------------------------------------------------------------------------

function search(puzzle, grid, counter, depth, seed) {
  counter.nodes++;
  if (counter.lineSolves > counter.limit || counter.nodes > counter.nodeLimit) {
    return null;
  }
  const st = propagate(puzzle, grid, counter, seed);
  if (st === 'solved') return grid;
  if (st !== 'stuck') return null; // contradiction or budget
  const { width: W, height: H, rows, cols } = puzzle;
  // Choose the line with the fewest placements (> 1).
  const line = new Int8Array(Math.max(W, H));
  let best = null; // {isRow, index, count}
  for (let y = 0; y < H; y++) {
    let unk = 0;
    for (let x = 0; x < W; x++) {
      line[x] = grid[y * W + x];
      if (line[x] === UNKNOWN) unk++;
    }
    if (unk === 0) continue;
    const c = countPlacements(rows[y], line.subarray(0, W), 64);
    if (c <= 1) continue;
    if (!best || c < best.count) best = { isRow: true, index: y, count: c };
    if (c === 2) break;
  }
  if (!best) {
    for (let x = 0; x < W; x++) {
      let unk = 0;
      for (let y = 0; y < H; y++) {
        line[y] = grid[y * W + x];
        if (line[y] === UNKNOWN) unk++;
      }
      if (unk === 0) continue;
      const c = countPlacements(cols[x], line.subarray(0, H), 64);
      if (c <= 1) continue;
      if (!best || c < best.count) best = { isRow: false, index: x, count: c };
      if (c === 2) break;
    }
  }
  if (!best) return null; // stuck with no branchable line (should not happen)
  // Extract the chosen line.
  const clue = best.isRow ? rows[best.index] : cols[best.index];
  const n = best.isRow ? W : H;
  const cells = new Int8Array(n);
  if (best.isRow) {
    for (let x = 0; x < W; x++) cells[x] = grid[best.index * W + x];
  } else {
    for (let y = 0; y < H; y++) cells[y] = grid[y * W + best.index];
  }
  // A line with very many placements is a bad branch: first probe its own
  // unknown cells to shrink it, then re-pick. Only when probing stalls do
  // we fall back to branching on a single cell of the line.
  if (best.count > 32) {
    const lineCells = [];
    for (let i = 0; i < n; i++) {
      if (cells[i] === UNKNOWN) {
        lineCells.push(best.isRow ? best.index * W + i : i * W + best.index);
      }
    }
    const pr = probe(puzzle, grid, counter, 40, lineCells);
    if (pr === 'solved') return grid;
    if (pr === 'contradiction' || pr === 'budget') return null;
    if (pr === 'progress') return search(puzzle, grid, counter, depth);
    for (const value of [FILLED, EMPTY]) {
      if (counter.lineSolves > counter.limit || counter.nodes > counter.nodeLimit) {
        return null;
      }
      const copy = grid.slice();
      const idx = lineCells[0];
      copy[idx] = value;
      const found = search(puzzle, copy, counter, depth + 1, {
        row: (idx / W) | 0,
        col: idx % W,
      });
      if (found) return found;
    }
    return null;
  }
  const placements = enumPlacements(clue, cells, 512);
  if (placements) {
    for (const starts of placements) {
      if (counter.lineSolves > counter.limit || counter.nodes > counter.nodeLimit) {
        return null;
      }
      const copy = grid.slice();
      // A whole line changed outside propagate, so every perpendicular line
      // must be re-solved too: full propagation, no seed.
      if (best.isRow) {
        const y = best.index;
        for (let x = 0; x < W; x++) copy[y * W + x] = EMPTY;
        starts.forEach((s, j) => {
          for (let t = s; t < s + clue[j]; t++) copy[y * W + t] = FILLED;
        });
        const found = search(puzzle, copy, counter, depth + 1);
        if (found) return found;
      } else {
        const x = best.index;
        for (let y = 0; y < H; y++) copy[y * W + x] = EMPTY;
        starts.forEach((s, j) => {
          for (let t = s; t < s + clue[j]; t++) copy[t * W + x] = FILLED;
        });
        const found = search(puzzle, copy, counter, depth + 1);
        if (found) return found;
      }
    }
    return null;
  }
  // Too many placements to enumerate: branch on the line's first unknown
  // cell (filled first, then empty).
  let first = -1;
  for (let i = 0; i < n; i++) {
    if (cells[i] === UNKNOWN) {
      first = i;
      break;
    }
  }
  if (first < 0) return null;
  const firstIdx = best.isRow ? best.index * W + first : first * W + best.index;
  for (const value of [FILLED, EMPTY]) {
    if (counter.lineSolves > counter.limit || counter.nodes > counter.nodeLimit) {
      return null;
    }
    const copy = grid.slice();
    copy[firstIdx] = value;
    const found = search(puzzle, copy, counter, depth + 1, {
      row: (firstIdx / W) | 0,
      col: firstIdx % W,
    });
    if (found) return found;
  }
  return null;
}

// Direct check: does the grid satisfy every row and column clue? Used as a
// final guard on search results (a search bug must never ship an invalid
// grid as a solution).
function gridSatisfies(puzzle, grid) {
  const { width: W, height: H, rows, cols } = puzzle;
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < H; y++) {
    const line = [];
    let run = 0;
    for (let x = 0; x < W; x++) {
      if (grid[y * W + x] === FILLED) run++;
      else if (run > 0) {
        line.push(run);
        run = 0;
      }
    }
    if (run > 0) line.push(run);
    if (!same(line, rows[y])) return false;
  }
  for (let x = 0; x < W; x++) {
    const line = [];
    let run = 0;
    for (let y = 0; y < H; y++) {
      if (grid[y * W + x] === FILLED) run++;
      else if (run > 0) {
        line.push(run);
        run = 0;
      }
    }
    if (run > 0) line.push(run);
    if (!same(line, cols[x])) return false;
  }
  return true;
}

// ---------------------------------------------------------------------------
// Solve one puzzle. Work budgets are counts only (line solves / nodes).
// ---------------------------------------------------------------------------

function solvePuzzle(puzzle, budget) {
  const { width: W, height: H } = puzzle;
  const grid = new Int8Array(W * H); // all UNKNOWN
  const counter = {
    lineSolves: 0,
    nodes: 0,
    limit: budget.lineLimit,
    nodeLimit: budget.nodeLimit,
  };
  const st = propagate(puzzle, grid, counter);
  if (st === 'solved' && gridSatisfies(puzzle, grid)) return { grid, counter };
  if (st === 'contradiction' || st === 'budget') return { grid, counter };
  // Probe every unknown cell, round after round, until no more progress:
  // this is the workhorse that cracks most random puzzles outright.
  for (let round = 0; round < 8; round++) {
    const pr = probe(puzzle, grid, counter, 100000);
    if (pr === 'solved' && gridSatisfies(puzzle, grid)) return { grid, counter };
    if (pr === 'contradiction' || pr === 'budget') break;
    if (pr === 'none') break;
  }
  const st2 = propagate(puzzle, grid, counter);
  if (st2 === 'solved' && gridSatisfies(puzzle, grid)) return { grid, counter };
  if (st2 === 'stuck') {
    const found = search(puzzle, grid, counter, 0);
    if (found && gridSatisfies(puzzle, found)) return { grid: found, counter };
  }
  return { grid, counter };
}

// ---------------------------------------------------------------------------
// Main: solve every puzzle in the input dir, in id order.
// Per-puzzle line-solve caps scale with size; a global cap guards the whole
// set. Nothing here reads a clock or any random source.
// ---------------------------------------------------------------------------

const inputDir = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const outputDir = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const GLOBAL_LINE_LIMIT = 350000;
const globalCounter = { used: 0 };

for (const id of readdirSync(inputDir).sort()) {
  let text;
  try {
    text = readFileSync(join(inputDir, id, 'puzzle.txt'), 'utf8');
  } catch {
    continue;
  }
  const puzzle = parsePuzzle(text);
  const cells = puzzle.width * puzzle.height;
  // The whole set shares one 60 s wall, so the work budget is set for a
  // ~10-15 s total run: the small/medium puzzles solve far below their cap,
  // and the big ones are cut off early instead of burning the wall (they
  // need far more than any affordable cap on this distribution).
  const perPuzzle =
    cells <= 900 ? 120000 : cells <= 2600 ? 150000 : 80000;
  const remaining = GLOBAL_LINE_LIMIT - globalCounter.used;
  const budget = {
    lineLimit: Math.max(2000, Math.min(perPuzzle, remaining)),
    nodeLimit: 200000,
  };
  const { grid, counter } = solvePuzzle(puzzle, budget);
  globalCounter.used += counter.lineSolves;
  mkdirSync(join(outputDir, id), { recursive: true });
  writeFileSync(join(outputDir, id, 'solution.txt'), gridText(puzzle, grid));
}
