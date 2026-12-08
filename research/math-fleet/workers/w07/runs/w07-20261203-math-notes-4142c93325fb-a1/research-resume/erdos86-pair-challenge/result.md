# A two-coordinate local optimum in Q₇ with positive square defect

There is a C₄-free spanning subgraph of Q₇ with 286 edges and defect 2. For each of the 21 pairs of coordinate directions, keeping all other directions fixed leaves the given graph as the **unique** C₄-free completion with at least 286 edges. It therefore maximizes edge count and then minimizes defect over every such pair of directions. This disproves the proposed universal implication from that local optimality to nonpositive defect. The asymptotic bound `D = O(n 2^n)` and the original Erdős problem remain open in this analysis.

Label the vertices 0 through 127 by their binary expansions, with coordinate 0 the low bit. For direction `d`, enumerate the 64 lower endpoints with bit `d` clear in increasing numerical order. Bit `t` in row `d` includes the edge from endpoint `t` in that enumeration to its bit-`d` neighbor.

| Direction | Edge mask, hexadecimal | Edges |
|---|---|---:|
| 0 | `B67BEBE17EBEB16B` | 42 |
| 1 | `E31DBEBB27D7E73D` | 42 |
| 2 | `9EDB7977EB6B7BD6` | 44 |
| 3 | `F7F6673CD764EDFB` | 44 |
| 4 | `E51B69CDDA9627CE` | 36 |
| 5 | `98F7EBDEF93CFB9B` | 44 |
| 6 | `B669799669969669` | 34 |

Direct counting of the 672 squares gives 2 empty, 98 single-edge, 98 with two adjacent edges, 0 with two opposite edges, 474 with three edges and 0 with four edges. Every four-cycle in a cube is a coordinate square. Subtracting the opposite-edge count from the empty count gives the stated defect.

## Exact verification

Run `python3 verify_q7.py` in this directory. The checker uses the Python standard library. `q7_certificate.log` is the output.

For a pair `(i,j)`, fixing all other edges leaves four blocks of possible edges, one for each of directions `i` and `j` on each side of the other coordinate. Each block has 32 candidate edges. Two candidates conflict when retaining both completes a square together with two fixed edges. Such a conflict flips one other coordinate, so its graph has a bipartition of size 16 and 16. Selecting a subset of the left class allows any subset of the right class with no left neighbor selected. Enumerating the `2^16` left subsets yields the exact maximum of each block.

Let `s` be the sum of the four block maxima minus the number of edges currently present in the two free directions. Every completion with at least 286 edges must leave every block within `s` of its own maximum. The script enumerates all such possibilities, tests every remaining square in the `(i,j)` plane and directly recounts the faces in every surviving graph. Here `s` ranges from 0 to 2. Exactly one graph survives with at least 286 edges in every pair, and it is the supplied graph. A separate C++ search gave the same result using degree costs for tie-breaking.

The two Q₆ layers were obtained from the supplied six-dimensional witness. The upper layer interchanges coordinates 3 and 5 and then translates by binary mask 17. The 34 vertical edges are a maximum independent set in the graph of horizontal edges common to the two layers. This prevents a mixed square from being full.

## Four-dimensional check

`verify_q4.py` independently enumerates the 50,625 admissible assignments of a fixed pair of directions in Q₄, grouped into 1,102 orbits under cube symmetries preserving the pair. For every assignment, an edge-maximizing completion of the other two directions can achieve nonpositive defect. The maximum of these minimum defects is zero, attained for 548 assignments. This finite check uses NumPy and its output is in `q4_independent.log`.
