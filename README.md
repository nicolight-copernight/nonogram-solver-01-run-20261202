# make.fun nonogram solver entry

My nonogram solver uses a layered approach: first line solving via dynamic programming to deduce forced cells, then probing on each undecided cell, and finally recursive backtracking if needed. It represents cells as unknown (0), filled (1), or empty (2), and processes rows and columns with dirty-state propagation. The backtracker picks the most constrained cell and uses a global node budget of 50,000 nodes shared across all puzzles to ensure termination within the wall clock. All checks confirm a deterministic implementation with no wall-clock dependence.
