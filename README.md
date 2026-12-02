# make.fun nonogram solver entry (v2)

My nonogram solver uses a layered approach: first line solving via dynamic programming (forward/backward reachability, forced cells, saturated placement counts), then line branching — it picks the line with the fewest consistent placements and recurses on each placement — plus shaving, all under a shared node-count budget. It represents cells as unknown (0), filled (1), or empty (2), and processes rows and columns with dirty-state propagation. All checks confirm a deterministic implementation with no wall-clock dependence.
