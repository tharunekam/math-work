# Complete electrical orientation enumeration

The domino electrical graph has positive doubled conductance 1 or 4 on each edge. A square has effective doubled conductance 2.

For each partial orientation assignment, the algorithm constructs two completed networks by assigning each undecided edge conductance 1 or conductance 4. Rayleigh monotonicity places every descendant network's effective conductance between these two values.

The grounded interior Laplacian is positive definite. After adjoining the top-boundary voltage variable and subtracting 2 from its diagonal, the block determinant equals the positive interior determinant times the effective doubled conductance minus 2. Integer Bareiss elimination therefore determines each bound's sign exactly.

A positive lower-bound determinant excludes the entire subtree. A negative upper-bound determinant also excludes the subtree. Each excluded subtree contributes its exact power-of-two assignment count to a coverage total. Each surviving leaf has its determinant and coordinate reconstruction checked. The total must equal 2 raised to the number of edges.

The existing signed dual reconstruction, label bound, distinctness test, overlap check and exact area check validate each surviving square. The original network is reconstructed as a positive control.

The new method independently reproduces all67 earlier complete runs on graphs of at most16 edges. It covers1,797,120 assignments in63,481 nodes and2.223 seconds in the V8 runtime. Allfive feasible squares and every rejection reason match the earlier enumeration.

Run the complete method on the archived input array with

```sh
node domino_network_dual.mjs domino-network-stretched-inputs.json 126 24 monotone
```

The complete21–24-edge search is in progress at this checkpoint. Its finite scope is the114 archived graph topologies, with primitive domino labels at most126. The original complete-prefix problem remains open.
