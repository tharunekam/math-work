# The 102-cell lower bound

The 102-cell seven-red search returned UNSAT in 143,052 visited nodes. A 101-cell coloring with seven reds exists at positions 16, 21, 38, 45, 62, 67, 84. The result suggests a route to 21 reds in the full coloring by partitioning its first 277 positions into two intervals of 102 cells and one of 73. The five-red lower bound on 73 cells is already kernel-checked. The 102-cell result is currently a native search certificate. A Lean theorem for it is pending.

Compile `range.cpp` with `g++ -std=c++17 -O3 range.cpp -o range`, then run `./range 102 7`. Each node enforces the red arithmetic-progression restriction on newly selected points and branches on an unhit seventeen-term progression. Disjoint unhit residual progressions provide a lower bound on the remaining choices. Finding a solution stops the search and records the actual red positions.

A separate test on the four initial seventeen-cell blocks covers 72,641 red-AP-free coordinate choices by four disjoint residual rows after removing forced-blue cells. A further 3,671 require additional propagation under this test.
