// Nonogram solver v2 — line DP propagation + line branching + shaving, node-budgeted.
// Reads MAKEFUN_INPUT_DIR/<id>/puzzle.txt, writes MAKEFUN_OUTPUT_DIR/<id>/solution.txt
// for every instance directory. Deterministic; node budget only (never wall clock).
import { mkdirSync, readdirSync, readFileSync, writeFileSync, statSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0, FILLED = 1, EMPTY = 2;

// ---------- constants ----------
const ENUM_CAP = 4;      // max placements branched per chosen line (when saturated count > 3)
const PROBE_NODES = 8;   // node cost charged for a full shave pass of one line

// ---------- line DP ----------
// State machine: (i, j) = cells 0..i-1 decided, first j blocks placed.
//   gap transition:   (i,j) -> (i+1,j)     if cells[i] != FILLED
//   block transition: (i,j) -> (i+len+1, j+1) if cells[i..i+len-1] != EMPTY and
//                     (i+len == L or cells[i+len] != FILLED — separator empty)
// Gives: contradiction check, forced cells (exact), saturated placement count, and
// (via enumeratePlacements on the same arrays) actual placements.

const G_buf = { on: null, feas: null, np: null, W: 0, K: 0 };

function lineCompute(clue, line, L) {
  const k = clue.length;
  const W = L + 1;
  const N = (k + 1) * W;
  const on = G_buf.on && G_buf.W === W && G_buf.K === k ? G_buf.on : new Uint8Array(N);
  const feas = G_buf.feas && G_buf.W === W && G_buf.K === k ? G_buf.feas : new Uint8Array(N);
  const np = G_buf.np && G_buf.W === W && G_buf.K === k ? G_buf.np : new Uint8Array(N);
  G_buf.on = on; G_buf.feas = feas; G_buf.np = np; G_buf.W = W; G_buf.K = k;
  on.fill(0); feas.fill(0); np.fill(0);

  // forward reachability
  on[0] = 1;
  for (let i = 0; i <= L; i++) {
    for (let j = 0; j <= k; j++) {
      const s = j * W + i;
      if (!on[s]) continue;
      if (i < L && line[i] !== FILLED) on[j * W + i + 1] = 1;
      if (j < k) {
        const len = clue[j];
        const e = i + len;
        if (e <= L) {
          let ok = true;
          for (let t = i; t < e; t++) if (line[t] === EMPTY) { ok = false; break; }
          if (ok) {
            if (e === L) on[(j + 1) * W + L] = 1;
            else if (line[e] !== FILLED) on[(j + 1) * W + e + 1] = 1;
          }
        }
      }
    }
  }
  if (!on[k * W + L]) return null;

  // backward feasibility
  feas[k * W + L] = 1;
  for (let i = L; i >= 0; i--) {
    for (let j = k; j >= 0; j--) {
      const s = j * W + i;
      let f = feas[s];
      if (!f && i < L && line[i] !== FILLED) f = feas[j * W + i + 1] === 1;
      if (!f && j < k) {
        const len = clue[j];
        const e = i + len;
        if (e <= L) {
          let ok = true;
          for (let t = i; t < e; t++) if (line[t] === EMPTY) { ok = false; break; }
          if (ok) {
            if (e === L) f = feas[(j + 1) * W + L] === 1;
            else if (line[e] !== FILLED) f = feas[(j + 1) * W + e + 1] === 1;
          }
        }
      }
      feas[s] = f ? 1 : 0;
    }
  }
  if (!feas[0]) return null;

  // saturated placement count (cap 5)
  const CAPC = 5;
  for (let i = L; i >= 0; i--) {
    for (let j = k; j >= 0; j--) {
      const s = j * W + i;
      if (!feas[s]) { np[s] = 0; continue; }
      let c = (i === L && j === k) ? 1 : 0;
      if (i < L && line[i] !== FILLED) {
        c += np[j * W + i + 1];
        if (c > CAPC) c = CAPC;
      }
      if (j < k && c < CAPC) {
        const len = clue[j];
        const e = i + len;
        if (e <= L) {
          let ok = true;
          for (let t = i; t < e; t++) if (line[t] === EMPTY) { ok = false; break; }
          if (ok) {
            if (e === L) c += np[(j + 1) * W + L];
            else if (line[e] !== FILLED) c += np[(j + 1) * W + e + 1];
            if (c > CAPC) c = CAPC;
          }
        }
      }
      np[s] = c;
    }
  }
  const count = np[0];

  // forced cells: empty possibility and fill possibility per cell
  const forcedFill = new Uint8Array(L);
  const forcedEmpty = new Uint8Array(L);
  for (let i = 0; i < L; i++) {
    if (line[i] === FILLED) { forcedFill[i] = 1; continue; }
    for (let j = 0; j <= k; j++) {
      if (on[j * W + i] && feas[j * W + i + 1]) { forcedEmpty[i] = 1; break; }
    }
    if (!forcedEmpty[i]) {
      // cell i empty as the separator after a block of clue[j] at s = i - len
      for (let j = 0; j < k; j++) {
        const s = i - clue[j];
        if (s < 0 || !on[j * W + s] || !feas[(j + 1) * W + i + 1]) continue;
        let ok = true;
        for (let t = s; t < i; t++) if (line[t] === EMPTY) { ok = false; break; }
        if (ok) { forcedEmpty[i] = 1; break; }
      }
    }
  }
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let i = 0; i + len <= L; i++) {
      const s = j * W + i;
      if (!on[s] || line[i + len - 1] === EMPTY) continue;
      let ok = true;
      for (let t = i; t < i + len; t++) if (line[t] === EMPTY) { ok = false; break; }
      if (!ok) continue;
      if (i + len === L) {
        if (feas[(j + 1) * W + L]) for (let t = i; t < i + len; t++) forcedFill[t] = 1;
      } else if (line[i + len] !== FILLED) {
        if (feas[(j + 1) * W + i + len + 1]) for (let t = i; t < i + len; t++) forcedFill[t] = 1;
      }
    }
  }
  const result = new Int8Array(L);
  let contradiction = false;
  for (let i = 0; i < L; i++) {
    if (forcedFill[i] && forcedEmpty[i]) result[i] = UNKNOWN;
    else if (forcedFill[i]) result[i] = FILLED;
    else if (forcedEmpty[i]) result[i] = EMPTY;
    else { contradiction = true; break; }
  }
  if (contradiction) return null;
  return { result, count, L, k, on, feas, np, W, line: Int8Array.from(line), clue: clue.slice() };
}

// Enumerate up to cap placements of a line from the DP data. Deterministic DFS:
// gap before block, blocks in clue order. Used only when count <= cap*1 approximate.
function enumeratePlacements(dp, cap) {
  const { W, feas, line, clue, L } = dp;
  const k = dp.k;
  const out = [];
  const blockStarts = [];
  function dfs(i, j) {
    if (out.length >= cap) return;
    if (i === L && j === k) {
      const bits = new Uint8Array(L);
      for (let b = 0; b < blockStarts.length; b++) {
        const st = blockStarts[b];
        for (let t = st; t < st + clue[b]; t++) bits[t] = 1;
      }
      out.push(bits);
      return;
    }
    if (i < L && line[i] !== FILLED && feas[j * W + i + 1]) dfs(i + 1, j);
    if (out.length >= cap) return;
    if (j < k) {
      const len = clue[j];
      const e = i + len;
      if (e <= L) {
        let ok = true;
        for (let t = i; t < e; t++) if (line[t] === EMPTY) { ok = false; break; }
        if (ok) {
          if (e === L) {
            if (j + 1 === k) { blockStarts.push(i); dfs(L, k); blockStarts.pop(); }
          } else if (line[e] !== FILLED && feas[(j + 1) * W + e + 1]) {
            blockStarts.push(i); dfs(e + 1, j + 1); blockStarts.pop();
          }
        }
      }
    }
  }
  dfs(0, 0);
  return out;
}

// ---------- solver core ----------
let NODES = 0; // shared across all puzzles of this run

// Propagate dirty lines to fixed point. Mutates dirtyRows/dirtyCols in place.
// dirtyRows/dirtyCols are Uint8Array; pass all-1 to repropagate everything.
function propagate(puzzle, grid, dirtyRows, dirtyCols) {
  const rowBuf = new Int8Array(puzzle.width);
  const colBuf = new Int8Array(puzzle.height);
  let pass = 0;
  while (pass++ < 400) {
    let changed = false;
    for (let y = 0; y < puzzle.height; y++) {
      if (!dirtyRows[y]) continue;
      dirtyRows[y] = 0;
      const cs = puzzle.rows[y];
      const off = y * puzzle.width;
      for (let x = 0; x < puzzle.width; x++) rowBuf[x] = grid[off + x];
      const r = lineCompute(cs, rowBuf, puzzle.width);
      if (!r) return 'contra';
      for (let x = 0; x < puzzle.width; x++) {
        if (r.result[x] !== rowBuf[x]) {
          grid[off + x] = r.result[x];
          dirtyCols[x] = 1;
          changed = true;
        }
      }
    }
    for (let x = 0; x < puzzle.width; x++) {
      if (!dirtyCols[x]) continue;
      dirtyCols[x] = 0;
      const cs = puzzle.cols[x];
      for (let y = 0; y < puzzle.height; y++) colBuf[y] = grid[y * puzzle.width + x];
      const r = lineCompute(cs, colBuf, puzzle.height);
      if (!r) return 'contra';
      for (let y = 0; y < puzzle.height; y++) {
        if (r.result[y] !== colBuf[y]) {
          grid[y * puzzle.width + x] = r.result[y];
          dirtyRows[y] = 1;
          changed = true;
        }
      }
    }
    if (!changed) break;
  }
  return 'ok';
}

function isSolved(puzzle, grid) {
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return false;
  return true;
}

// Scan all unsolved lines, return candidates {type, idx, count} sorted by count asc,
// rows before cols on ties, smaller idx first.
function scanCandidates(puzzle, grid) {
  const H = puzzle.height, W = puzzle.width;
  const cand = [];
  let minCount = Infinity;
  for (let y = 0; y < H; y++) {
    let unk = false;
    for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) { unk = true; break; }
    if (!unk) continue;
    const buf = new Int8Array(W);
    for (let x = 0; x < W; x++) buf[x] = grid[y * W + x];
    const dp = lineCompute(puzzle.rows[y], buf, W);
    if (!dp) return null; // contradiction found during scan
    if (dp.count >= 2) {
      if (dp.count < minCount) minCount = dp.count;
      cand.push({ type: 'row', idx: y, clue: puzzle.rows[y], buf, count: dp.count });
    }
  }
  for (let x = 0; x < W; x++) {
    let unk = false;
    for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) { unk = true; break; }
    if (!unk) continue;
    const buf = new Int8Array(H);
    for (let y = 0; y < H; y++) buf[y] = grid[y * W + x];
    const dp = lineCompute(puzzle.cols[x], buf, H);
    if (!dp) return null;
    if (dp.count >= 2) {
      if (dp.count < minCount) minCount = dp.count;
      cand.push({ type: 'col', idx: x, clue: puzzle.cols[x], buf, count: dp.count });
    }
  }
  cand.sort((a, b) => a.count - b.count || (a.type === b.type ? a.idx - b.idx : a.type === 'row' ? -1 : 1));
  return { cand, minCount };
}

// Shave: probe unknown cells of one line; where one value propagates to a contradiction,
// commit the opposite value in place. Returns true if any cell was newly forced.
function shaveLine(puzzle, grid, type, idx) {
  const W = puzzle.width, H = puzzle.height;
  const L = type === 'row' ? W : H;
  const other = type === 'row' ? 'col' : 'row';
  let changed = false;
  for (let i = 0; i < L; i++) {
    const p = type === 'row' ? idx * W + i : i * W + idx;
    if (grid[p] !== UNKNOWN) continue;
    for (let m = 0; m < 2; m++) {
      const v = m === 0 ? FILLED : EMPTY;
      const cg = Int8Array.from(grid);
      cg[p] = v;
      // touched lines: the probed line (idx) and the crossing line i
      const dirty = { row: new Uint8Array(H), col: new Uint8Array(W) };
      dirty[type][idx] = 1;
      dirty[other][i] = 1;
      if (propagate(puzzle, cg, dirty.row, dirty.col) === 'contra') {
        const v2 = v === FILLED ? EMPTY : FILLED;
        if (grid[p] === UNKNOWN) {
          grid[p] = v2;
          changed = true;
          const rr = new Uint8Array(H), cc = new Uint8Array(W);
          rr[idx] = 1; cc[i] = 1;
          propagate(puzzle, grid, rr, cc);
        }
        break;
      }
    }
  }
  return changed;
}

// Iterative depth-first search with branch-and-props.
// Frame: { grid, choices: Uint8Array[] | null, probed: boolean }
// choices === null means "needs expansion" (propagate, scan, maybe shave, then set choices).
function solvePuzzle(puzzle, budget) {
  const H = puzzle.height, W = puzzle.width;
  const root = new Int8Array(W * H).fill(UNKNOWN);
  let fallback = root; // last successfully propagated intermediate grid (budget-exhausted output)
  const stack = [{ grid: root, choices: null, probed: false }];
  while (stack.length > 0) {
    if (NODES >= budget) break;
    const top = stack[stack.length - 1];
    if (top.choices === null) {
      // expand: propagate, then shave rounds until min count <= 3 or no progress, then branch
      let branch = null;
      for (let guard = 0; guard < 60; guard++) {
        const dr = new Uint8Array(H).fill(1);
        const dc = new Uint8Array(W).fill(1);
        const pr = propagate(puzzle, top.grid, dr, dc);
        if (pr === 'contra') { branch = null; break; }
        fallback = top.grid;
        if (isSolved(puzzle, top.grid)) return top.grid;

        const scan = scanCandidates(puzzle, top.grid);
        if (!scan || scan.cand.length === 0) { branch = null; break; }
        const best = scan.cand[0];
        if (best.count <= 3 || guard >= 50 || NODES + PROBE_NODES >= budget) {
          branch = best;
          break;
        }
        NODES += PROBE_NODES;
        if (!shaveLine(puzzle, top.grid, best.type, best.idx)) {
          branch = best; // no progress: branch on it anyway
          break;
        }
        // shaved something: loop to re-propagate and re-scan
      }
      if (!branch) { stack.pop(); continue; }

      // recompute DP for the chosen line right now (buffers are shared/global)
      {
        const buf2 = new Int8Array(branch.buf.length);
        if (branch.type === 'row') for (let i = 0; i < buf2.length; i++) buf2[i] = top.grid[branch.idx * W + i];
        else for (let i = 0; i < buf2.length; i++) buf2[i] = top.grid[i * W + branch.idx];
        const dp = lineCompute(branch.clue, buf2, buf2.length);
        if (!dp) { stack.pop(); continue; }
        const cap = dp.count <= 3 ? dp.count : ENUM_CAP;
        top.choices = enumeratePlacements(dp, cap);
        top.branchType = branch.type;
        top.branchIdx = branch.idx;
      }
      if (top.choices.length === 0) { stack.pop(); continue; }
      continue;
    }
    // consume next choice
    if (top.choices.length === 0) { stack.pop(); continue; }
    const bits = top.choices.shift();
    NODES++;
    if (NODES >= budget) break;
    const ng = Int8Array.from(top.grid);
    const H2 = H, W2 = W;
    if (top.branchType === 'row') {
      for (let i = 0; i < W2; i++) ng[top.branchIdx * W2 + i] = bits[i] ? FILLED : EMPTY;
    } else {
      for (let i = 0; i < H2; i++) ng[i * W2 + top.branchIdx] = bits[i] ? FILLED : EMPTY;
    }
    stack.push({ grid: ng, choices: null, probed: false });
  }
  // budget exhausted (or budget < 1): return the fallback grid for best-effort output
  return isSolved(puzzle, fallback) ? fallback : fallback;
}

// ---------- puzzle I/O ----------
function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = lines.slice(1, 1 + height).map(clue);
  const cols = lines.slice(1 + height, 1 + height + width).map(clue);
  return { width: width, height: height, rows, cols };
}

function gridText(puzzle, grid) {
  const out = [];
  for (let y = 0; y < puzzle.height; y++) {
    let row = '';
    for (let x = 0; x < puzzle.width; x++) row += grid[y * puzzle.width + x] === FILLED ? '#' : '.';
    out.push(row);
  }
  return out.join('\n') + '\n';
}

// ---------- main ----------
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const TOTAL_NODE_BUDGET = Number(process.env.NODE_BUDGET ?? 400000);

const ids = readdirSync(I).filter((f) => statSync(join(I, f)).isDirectory()).sort();
for (const id of ids) {
  const puzzle = readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const res = solvePuzzle(puzzle, TOTAL_NODE_BUDGET);
  const grid = res ?? null;
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(puzzle, grid));
}
