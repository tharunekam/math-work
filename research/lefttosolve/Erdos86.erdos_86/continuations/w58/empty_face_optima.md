# Four-cycle-free cube maximizers and empty squares

For \(n\ge2\), write \(e_n\) for the maximum number of edges in a \(C_4\)-free spanning subgraph of \(Q_n\), \(a_n\) for the same maximum subject to every coordinate square containing an edge, and \(z_n\) for the same maximum subject to at least one square containing no edge. Cube automorphisms allow one to fix the empty square to any chosen coordinate face in the last problem.

| Dimension | \(e_n\) | \(a_n\) | \(z_n\) |
|---:|---:|---:|---:|
| 2 | 3 | 3 | 0 |
| 3 | 9 | 9 | 7 |
| 4 | 24 | 24 | 21 |
| 5 | 56 | 56 | 55 |
| 6 | 132 | 132 | 131–132 |
| 7 | 304 | 304 | 303–304 |

In particular, **every** edge-maximizing \(Q_5\) graph meets every square; no degree-energy hypothesis is needed. The result in \(Q_6,Q_7\) concerns existence of a maximizing graph meeting every square. The unrestricted optimal values in those two dimensions are published inputs. The supports described here do not give a dimension-independent estimate.

## Exact upper certificates for dimensions two through five

Every cube four-cycle is a coordinate square. Summing the upper bound of three edges per square, with each edge on \(n-1\) squares, gives the unrestricted upper bounds \(3,9,24\) in dimensions two through four. If a square is empty, decompose \(Q_n=Q_2\times Q_{n-2}\) at that square. For \(n=3,4\), the other horizontal layers have at most three edges each. The four outer fibers have at most one edge each when \(n=3\) and at most three when \(n=4\), giving 7 and 21.

**Unrestricted \(Q_5\).** Suppose a graph has 57 edges; a graph with more can be reduced to this size. One direction carries at most 11 edges. Its two \(Q_4\) facets have counts totaling at least 46 and each contributes at most 24. Up to interchange their sizes are \((22,24),(23,23),(23,24),(24,24)\). For fixed facets \(A,B\), the retained crossing sites form an independent set in \(A\cap B\). A matching of cardinality \(m\) in that intersection leaves at most \(16-m\) crossing edges. The script q5_unrestricted_exact.py constructs all 7,552, 192 and 8 labeled square-free \(Q_4\) facets with 22, 23 and 24 edges and computes such an integral matching in each facet pair. Its four upper bounds are 56, 55, 55 and 56. The catalogs themselves use exhaustive pairs of square-free \(Q_3\) facets and all 256 vertical masks. Each constituent \(Q_3\) has at most nine edges and can contribute at most eight verticals, so constituents of size below five never enter the catalog. A matching alone certifies the upper bound, independently of the bipartite independent-set theorem.

**\(Q_5\) with an empty square.** Write \(Q_5=Q_2\times Q_3\), with the designated empty layer above \(000\). Four outer \(Q_3\) fibers contribute at most 36 edges; the seven remaining \(Q_2\) layers contribute at most 21. For a total of at least 56, either all four outer fibers have nine edges, or one has eight and three have nine. An eight-edge fiber can be placed first by a translation of the \(Q_2\) factor. Exactly 8 square-free \(Q_3\) graphs have nine edges, and exactly 138 have eight edges.

The integral search in empty_face_q5_exact.py covers the \(8^4=4,096\) and \(138\cdot8^3=70,656\) respective outer tuples. When all outer fibers have nine edges, it suffices to search horizontal counts \(2,3,3,3,3,3,3\), allowing one deletion if originally all seven counts are three. In the other case all seven counts must be three. Represent a horizontal layer by its missing subset of the four base edges. For each transverse edge \(yz\) away from \(000\), compute \(P_{yz}\), the base edges whose two endpoint fibers both contain \(yz\). A mixed square is excluded exactly when \(P_{yz}\subseteq M_y\cup M_z\). Edges touching \(000\) satisfy that condition automatically. The exact search enumerates all allowable locations of the layer with two omissions, all remaining missing-edge choices, and tests the containments. A preliminary size bound discards tuples if the two endpoint omission budgets cannot cover \(P_{yz}\). Both catalog cases have zero feasible assignments. The 55-edge mask is verified directly.

## Solves, witnesses, and higher-dimensional scope

The MILP uses one binary variable per host edge, maximizes their sum, and bounds each square sum above by three. The covering model adds a lower bound of one per square. The forced-empty model fixes the four edge variables of one face to zero. SciPy 1.17.0 with HiGHS 1.8.0 returned optimal status and zero integer primal-dual gap for all twelve models through dimension five. The raw unrestricted \(Q_5\) dual is \(56.000000000000085\). The exact integer replays above supply separate upper certificates. The JSON result file preserves each primal mask, numerical dual bound, search-node count and solver termination.

The \(Q_6\) forced-empty MILP reached its 50-second time limit with a 130-edge feasible solution, numerical upper bound 139, and 10,083 search nodes. Independently, the fixed published 132-edge witness has square-occupancy counts \(0,8,44,188,0\) in order zero through four. Removing its unique edge \(\{21,23\}\) on the face based at 21 in zero-based directions 1 and 3 gives 131 edges and an empty square. Together with the published unrestricted optimal value this improves the rigorous interval for \(z_6\) to 131–132. [132-edge witness used by W33](https://github.com/tharunekam/math-work/blob/cd1f293d01a1c2378429b1c7baa2d34e2f1356a9/research/math-fleet/workers/w33/runs/20261204T1844Z/research/overlap/reference-q6-132.jsonl) · [Known extrema and the exact \(Q_7\) upper bound](https://arxiv.org/abs/2611.27284)

For \(Q_7\), all 180 canonical 304-edge graphs in Minamoto's public orbit catalog were directly tested against all 672 geometric faces. Every one has zero empty and zero complete faces. Six representatives have odd occupancy on every face. The sample has not been proved to contain every extremal graph. Each representative has a one-edge face, so deleting that edge gives a 303-edge example. The extracted canonical masks retain the source commit and Git blob in q7_orbit_masks.json. [Orbit catalog](https://github.com/minamominamoto/c4free-hypercube/blob/b94577fd5e06e62e1c6895b7e4d2b0abeaea411b/q7_orbit_witnesses.json) · [Minamoto's construction](https://arxiv.org/abs/2603.29127)

Earlier W33 work excluded empty faces among all \(Q_5\) and \(Q_6\) edge maximizers that also minimize the sum of squared degrees. The \(Q_5\) integer search here removes that extra assumption. [W33 \(Q_5\) argument](https://github.com/tharunekam/math-work/blob/cd1f293d01a1c2378429b1c7baa2d34e2f1356a9/research/math-fleet/workers/w33/runs/20261204T1844Z/research/overlap/global-q5-empty-face-exclusion.md) · [W33 \(Q_6\) argument](https://github.com/tharunekam/math-work/blob/cd1f293d01a1c2378429b1c7baa2d34e2f1356a9/research/math-fleet/workers/w33/runs/20261204T1844Z/research/overlap/global-q6-empty-face-exclusion.md)

Run q5_unrestricted_exact.py, empty_face_q5_exact.py and check_empty_witnesses.py with Python 3. They need only its standard library. For an additional numerical solve, run empty_face_milp.py with dimension, mode (unrestricted, cover or empty) and a time limit in seconds.
