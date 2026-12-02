// Required imports
const fs = require('fs');

// Puzzle data structure
class Puzzle {
  constructor(width, height, rows, cols) {
    this.width = width;
    this.height = height;
    this.rows = rows;
    this.cols = cols;
  }
}

// Read puzzle
function readPuzzleFromFile(file) {
  const text = fs.readFileSync(file, 'utf8').trim();
  const lines = text.split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const rowClues = lines.slice(1, 1 + height).map(line =>
    line === '0' ? [] : line.split(' ').map(Number)
  );
  const colClues = lines.slice(1 + height).map(line =>
    line === '0' ? [] : line.split(' ').map(Number)
  );
  return new Puzzle(width, height, rowClues, colClues);
}

// Build grid string
function gridToString(grid, width, height) {
  const resultLines = [];
  for (let y = 0; y < height; y++) {
    const row = [];
    for (let x = 0; x < width; x++) {
      const cell = grid[y * width + x];
      row.push(cell === 1 ? '#' : '.'); // FILLED=1 -> '#', otherwise '.'
    }
    resultLines.push(row.join(''));
  }
  return resultLines.join('\n') + '\n';
}

// Make a copy of an array
function copyArray(arr) {
  return new Int8Array(arr);
}

// Compare grids
function gridsEqual(a, b) {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
  return true;
}

// Main nonogram solver class
class NonogramSolver {
  constructor() {
    this.UNKNOWN = 0;
    this.FILLED = 1;
    this.EMPTY = 2;
  }

  // Solve a single line using DP to compute canFill and canEmpty
  solveLine(line, clue) {
    const L = line.length;
    const k = clue.length;

    // Precompute prefix sums
    const emptyBefore = new Int32Array(L + 1);
    const filledBefore = new Int32Array(L + 1);
    for (let i = 0; i < L; i++) {
      emptyBefore[i + 1] = emptyBefore[i] + (line[i] === this.EMPTY ? 1 : 0);
      filledBefore[i + 1] = filledBefore[i] + (line[i] === this.FILLED ? 1 : 0);
    }

    const noEmptyIn = (a, b) => emptyBefore[b] - emptyBefore[a] === 0;
    const noFilledIn = (a, b) => filledBefore[b] - filledBefore[a] === 0;

    // Forward DP
    const W1 = L + 1;
    const fwd = new Uint8Array((k + 1) * W1);
    for (let i = 0; i <= L; i++) {
      fwd[i] = noFilledIn(0, i) ? 1 : 0;
    }
    for (let j = 1; j <= k; j++) {
      const len = clue[j-1];
      for (let i = 1; i <= L; i++) {
        let ok = (fwd[j*W1 + i-1] === 1) && (line[i-1] !== this.FILLED);
        const s = i - len;
        if (!ok && s >= 0 && noEmptyIn(s, i)) {
          if (j === 1) {
            ok = (fwd[s] === 1);
          } else {
            ok = (s >= 1) && (line[s-1] !== this.FILLED) && (fwd[(j-1)*W1 + s-1] === 1);
          }
        }
        fwd[j*W1 + i] = ok ? 1 : 0;
      }
    }
    if (fwd[k*W1 + L] !== 1) return null;

    // Backward DP
    const W2 = L + 2;
    const bwd = new Uint8Array((k+1)*W2);
    for (let i = 0; i <= L; i++) {
      bwd[k*W2 + i] = noFilledIn(i, L) ? 1 : 0;
    }
    for (let j = k-1; j >= 0; j--) {
      const len = clue[j];
      for (let i = L-1; i >= 0; i--) {
        let ok = (line[i] !== this.FILLED) && (bwd[j*W2 + i+1] === 1);
        const e = i + len;
        if (!ok && e <= L && noEmptyIn(i, e)) {
          if (j === k-1) {
            ok = (bwd[k*W2 + e] === 1);
          } else {
            ok = (e < L) && (line[e] !== this.FILLED) && (bwd[(j+1)*W2 + e+1] === 1);
          }
        }
        bwd[j*W2 + i] = ok ? 1 : 0;
      }
    }

    // Check canFill and canEmpty for each cell
    const canFill = new Uint8Array(L);
    const canEmpty = new Uint8Array(L);
    // We'll use fillMark to count times a cell is covered by a valid block
    const fillMark = new Int32Array(L + 1);

    // Check for each cell if it can be empty by checking the DP tables
    for (let c = 0; c < L; c++) {
      if (line[c] === this.FILLED) {
        canEmpty[c] = 0;
        continue;
      }
      for (let j = 0; j <= k; j++) {
        if (fwd[j*W1 + c] === 1 && bwd[j*W2 + c+1] === 1) {
          canEmpty[c] = 1;
          break;
        }
      }
    }

    // Check for each block placement if it is valid
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      for (let s = 0; s + len <= L; s++) {
        const e = s + len;
        if (!noEmptyIn(s, e)) continue;
        const left = (j === 0) ? (fwd[s] === 1) : (s >= 1) && (line[s-1] !== this.FILLED) && (fwd[j*W1 + s-1] === 1);
        if (!left) continue;
        const right = (j === k-1) ? (bwd[k*W2 + e] === 1) : (e < L) && (line[e] !== this.FILLED) && (bwd[(j+1)*W2 + e+1] === 1);
        if (!right) continue;
        // This placement is valid
        for (let x = s; x < e; x++) {
          fillMark[x]++;
        }
      }
    }

    for (let c = 0; c < L; c++) {
      canFill[c] = (fillMark[c] > 0) ? 1 : 0;
    }

    // Compute result: force only if exactly one is true
    const out = new Int8Array(L);
    for (let c = 0; c < L; c++) {
      const mustBeFilled = canFill[c] && !canEmpty[c];
      const mustBeEmpty = canEmpty[c] && !canFill[c];
      const canBeBoth = canFill[c] && canEmpty[c];
      if (!mustBeFilled && !mustBeEmpty && !canBeBoth) {
        return null; // contradiction
      }
      if (mustBeFilled) {
        out[c] = this.FILLED;
      } else if (mustBeEmpty) {
        out[c] = this.EMPTY;
      } else {
        out[c] = this.UNKNOWN;
      }
    }
    return out;
  }

  // Apply line solving with dirty state until fixed point
  lineSolve(puzzle, grid, dirtyRows = null, dirtyCols = null) {
    const rowBuf = new Int8Array(puzzle.width);
    const rowOut = new Int8Array(puzzle.width);
    const colBuf = new Int8Array(puzzle.height);
    const colOut = new Int8Array(puzzle.height);
    let changed;
    let maxTries = 1000; // Safety
    let tries = 0;

    do {
      changed = false;
      tries++;
      const rowDirty = dirtyRows || new Array(puzzle.height).fill(1);
      const colDirty = dirtyCols || new Array(puzzle.width).fill(1);

      // Process dirty rows
      for (let y = 0; y < puzzle.height; y++) {
        if (!rowDirty[y]) continue;
        rowDirty[y] = 0;
        for (let x = 0; x < puzzle.width; x++) {
          rowBuf[x] = grid[y * puzzle.width + x];
        }
        const result = this.solveLine(rowBuf, puzzle.rows[y]);
        if (!result) return { status: 'contradiction' };
        for (let x = 0; x < puzzle.width; x++) {
          if (result[x] !== rowBuf[x]) {
            grid[y * puzzle.width + x] = result[x];
            colDirty[x] = 1;
            changed = true;
          }
        }
      }

      // Process dirty columns
      for (let x = 0; x < puzzle.width; x++) {
        if (!colDirty[x]) continue;
        colDirty[x] = 0;
        for (let y = 0; y < puzzle.height; y++) {
          colBuf[y] = grid[y * puzzle.width + x];
        }
        const result = this.solveLine(colBuf, puzzle.cols[x]);
        if (!result) return { status: 'contradiction' };
        for (let y = 0; y < puzzle.height; y++) {
          if (result[y] !== colBuf[y]) {
            grid[y * puzzle.width + x] = result[y];
            rowDirty[y] = 1;
            changed = true;
          }
        }
      }
    } while (changed && tries < maxTries);

    const solved = () => {
      for (let y = 0; y < puzzle.height; y++) {
        for (let x = 0; x < puzzle.width; x++) {
          if (grid[y * puzzle.width + x] === this.UNKNOWN) return false;
        }
      }
      return true;
    };
    const status = solved() ? 'solved' : 'stuck';
    return { status };
  }

  // Try a value and propagate
  tryCell(puzzle, grid, y, x, val) {
    const g = copyArray(grid);
    g[y * puzzle.width + x] = val;
    const dr = new Array(puzzle.height).fill(0);
    const dc = new Array(puzzle.width).fill(0);
    dr[y] = 1;
    dc[x] = 1;
    const r = this.lineSolve(puzzle, g, dr, dc);
    return { ...r, grid: g };
  }

  // Probing: check both assignments with optimal ordering
  probe(puzzle, grid) {
    // Collect all unknown cells with their constraints
    let unknownCells = [];
    let dirtyRows = new Array(puzzle.height).fill(0);
    let dirtyCols = new Array(puzzle.width).fill(0);

    // Count unknowns in each row and column
    let rowUnknowns = new Array(puzzle.height).fill(0);
    let colUnknowns = new Array(puzzle.width).fill(0);
    
    for (let y = 0; y < puzzle.height; y++) {
      for (let x = 0; x < puzzle.width; x++) {
        if (grid[y * puzzle.width + x] === this.UNKNOWN) {
          rowUnknowns[y]++;
          colUnknowns[x]++;
          dirtyRows[y] = 1;
          dirtyCols[x] = 1;
        }
      }
    }

    // Collect unknown cells with their constraint score
    for (let y = 0; y < puzzle.height; y++) {
      for (let x = 0; x < puzzle.width; x++) {
        if (grid[y * puzzle.width + x] === this.UNKNOWN) {
          // Score by minimum of row and column unknowns (fewer is better)
          const score = Math.min(rowUnknowns[y], colUnknowns[x]);
          unknownCells.push({score, y, x});
        }
      }
    }

    // Sort by score ascending (most constrained first)
    unknownCells.sort((a, b) => a.score - b.score);

    // Try cells in order of most constrained
    for (const {y, x} of unknownCells) {
      const idx = y * puzzle.width + x;
      
      // Try filled
      const filled = this.tryCell(puzzle, grid, y, x, this.FILLED);
      if (filled.status === 'solved') {
        grid.set(filled.grid);
        return 'solved';
      }
      
      // Try empty
      const empty = this.tryCell(puzzle, grid, y, x, this.EMPTY);
      if (filled.status === 'contradiction') {
        if (empty.status === 'solved') {
          grid.set(empty.grid);
          return 'solved';
        } else {
          // Empty is valid, set cell to empty and propagate
          grid[idx] = this.EMPTY;
          const result = this.lineSolve(puzzle, grid, dirtyRows, dirtyCols);
          if (result.status === 'solved') return 'solved';
          if (result.status === 'contradiction') return 'contradiction';
        }
      } else if (empty.status === 'contradiction') {
        // Filled is valid, set cell to filled and propagate
        grid[idx] = this.FILLED;
          const result = this.lineSolve(puzzle, grid, dirtyRows, dirtyCols);
          if (result.status === 'solved') return 'solved';
          if (result.status === 'contradiction') return 'contradiction';
      } else {
        // Both are valid, look for cells that are forced to the same state in both branches
        let changed = false;
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === this.UNKNOWN &&
              filled.grid[i] !== this.UNKNOWN &&
              filled.grid[i] === empty.grid[i]) {
            grid[i] = filled.grid[i];
            const y2 = Math.floor(i / puzzle.width);
            const x2 = i % puzzle.width;
            dirtyRows[y2] = 1;
            dirtyCols[x2] = 1;
            changed = true;
          }
        }
        
        if (changed) {
          const result = this.lineSolve(puzzle, grid, dirtyRows, dirtyCols);
          if (result.status !== 'stuck') return result.status;
        }
      }
      
      // If we get any result other than 'stuck', return it immediately
      const finalResult = this.lineSolve(puzzle, grid, dirtyRows, dirtyCols);
      if (finalResult.status !== 'stuck') return finalResult.status;
    }
    
    return 'stuck';
  }

  // Recursive backtracking with node budget
  backtrack(puzzle, grid, nodeBudget, used = { count: 0 }) {
    // Check budget first
    if (used.count >= nodeBudget) {
      return { status: 'stuck' };
    }
    used.count++;

    // Find the most constrained cell
    let bestRow = -1, bestCol = -1;
    let bestScore = Infinity;
    for (let y = 0; y < puzzle.height; y++) {
      for (let x = 0; x < puzzle.width; x++) {
        if (grid[y * puzzle.width + x] !== this.UNKNOWN) continue;
        // Count unknowns in the row and column
        let rowUnknowns = 0, colUnknowns = 0;
        for (let i = 0; i < puzzle.width; i++) {
          if (grid[y * puzzle.width + i] === this.UNKNOWN) rowUnknowns++;
        }
        for (let i = 0; i < puzzle.height; i++) {
          if (grid[i * puzzle.width + x] === this.UNKNOWN) colUnknowns++;
        }
        // Score by min unknowns
        const score = Math.min(rowUnknowns, colUnknowns);
        if (score < bestScore) {
          bestScore = score;
          bestRow = y;
          bestCol = x;
        }
      }
    }
    if (bestRow === -1) {
      return { status: 'solved' }; // already solved
    }

    // Try FILLED first
    const g1 = copyArray(grid);
    g1[bestRow * puzzle.width + bestCol] = this.FILLED;
    let dr = new Array(puzzle.height).fill(0);
    let dc = new Array(puzzle.width).fill(0);
    dr[bestRow] = 1;
    dc[bestCol] = 1;
    const res1 = this.lineSolve(puzzle, g1, dr, dc);
    if (res1.status === 'solved') {
      grid.set(g1);
      return { status: 'solved' };
    }
    if (res1.status === 'stuck') {
      // Continue with partial progress
    } else if (res1.status === 'contradiction') {
      // Try EMPTY
      const g2 = copyArray(grid);
      g2[bestRow * puzzle.width + bestCol] = this.EMPTY;
      dr = new Array(puzzle.height).fill(0);
      dc = new Array(puzzle.width).fill(0);
      dr[bestRow] = 1;
      dc[bestCol] = 1;
      const res2 = this.lineSolve(puzzle, g2, dr, dc);
      if (res2.status === 'solved') {
        grid.set(g2);
        return { status: 'solved' };
      }
      if (res2.status === 'stuck') {
        // Both are stuck? try deeper
        const back2 = this.backtrack(puzzle, g2, nodeBudget, used);
        if (back2.status === 'solved') {
          grid.set(g2);
          return { status: 'solved' };
        } else {
          // Both failed, contradiction
          return { status: 'contradiction' };
        }
      } else {
        return { status: 'contradiction' };
      }
    }

    // FILLED is not contradiction and not solved, try to backtrack on it
    const back1 = this.backtrack(puzzle, g1, nodeBudget, used);
    if (back1.status === 'solved') {
      grid.set(g1);
      return { status: 'solved' };
    }
    // Else try EMPTY
    const g2 = copyArray(grid);
    g2[bestRow * puzzle.width + bestCol] = this.EMPTY;
    dr = new Array(puzzle.height).fill(0);
    dc = new Array(puzzle.width).fill(0);
    dr[bestRow] = 1;
    dc[bestCol] = 1;
    const res2 = this.lineSolve(puzzle, g2, dr, dc);
    if (res2.status === 'solved') {
      grid.set(g2);
      return { status: 'solved' };
    }
    if (res2.status === 'stuck') {
      const back2 = this.backtrack(puzzle, g2, nodeBudget, used);
      if (back2.status === 'solved') {
        grid.set(g2);
        return { status: 'solved' };
      }
    }
    return { status: 'stuck' };
  }

  // Solve a puzzle
  solve(puzzle) {
    let grid = new Int8Array(puzzle.width * puzzle.height);
    // Line solve to fixed point
    let r = this.lineSolve(puzzle, grid);
    if (r.status === 'solved') return grid;
    if (r.status === 'contradiction') return grid; // best effort

    // Probe
    r.status = this.probe(puzzle, grid);
    if (r.status === 'solved') return grid;

    // If still stuck, use backtracking
    if (r.status === 'stuck') {
      // Adaptive node budget based on puzzle size
      const totalCells = puzzle.width * puzzle.height;
      const nodeBudget = 1000 + Math.floor(totalCells * 0.5);
      // Minimum 1000, maximum 5000
      const finalBudget = Math.min(5000, Math.max(1000, nodeBudget));
      console.log('Puzzle', puzzle.width, 'x', puzzle.height, 'cells:', totalCells, 'budget:', finalBudget);
      const used = { count: 0 };
      r = this.backtrack(puzzle, grid, finalBudget, used);
      // Even if not solved, return the best we have
    }
    return grid;
  }
}

// Main execution
const inputDir = process.env.MAKEFUN_INPUT_DIR || './input';
const outputDirBase = process.env.MAKEFUN_OUTPUT_DIR || './output';
const ids = fs.readdirSync(inputDir).filter(f => fs.statSync(`${inputDir}/${f}`).isDirectory()).sort();

const solver = new NonogramSolver();
for (const id of ids) {
  const inputPath = `${inputDir}/${id}/puzzle.txt`;
  const puzzle = readPuzzleFromFile(inputPath);
  const grid = solver.solve(puzzle);
  const outputDir = `${outputDirBase}/${id}`;
  fs.mkdirSync(outputDir, { recursive: true });
  fs.writeFileSync(`${outputDir}/solution.txt`, gridToString(grid, puzzle.width, puzzle.height));
}
