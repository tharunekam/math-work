# Covering every square by direction replacements at 55 edges in \(Q_5\)

Fix the horizontal square at vertex zero on axes 0 and 1. Exactly 1,736 labeled square-free 55-edge subgraphs have this square empty. Each has exactly one empty square. Every graph in this family admits a whole-direction replacement covering every square without any edge loss. Indeed every one reaches the unrestricted optimum of 56 edges in at most two such moves, retaining coverage after the first move.

| Maximum covered size in one direction replacement | Initial graphs | Minimum number of covered moves to 56 |
|---:|---:|---:|
| 55 | 768 | 2 |
| 56 | 968 | 1 |

The 768 intermediate graphs have size 55, and the last step increases size to 56. All moves allow any replacement of a single coordinate's parallel edge set. The other four parallel classes stay fixed. Both endpoints are square-free and a move is reversible as an edge-set replacement.

The previously recorded witness 0xb6df79ef7a97e95cbff4 reaches the covered optimum 0xb6df79ef7a97e95ebff4 by changing axis 1. For this witness the best covered total along axis 0 is only 54. The other three axes retain the empty square in a fixed transverse facet. Thus choosing the repair direction matters even in this one-step example.

## Complete initial catalog

Write \(Q_5=Q_2\times Q_3\), with the empty horizontal layer above \(000\). Its four outer \(Q_3\) fibers each have at most nine edges. The other seven horizontal \(Q_2\) layers each have at most three. Thus the sum of deficits from these eleven local maxima at 55 edges is two. Complete enumeration of the 4,096 edge masks in \(Q_3\) gives 468, 138 and 8 square-free fibers with 7, 8 and 9 edges respectively.

For every ordered tuple of four fibers of total deficit at most two, let \(r\) be the remaining deficit allowed among the seven nonroot horizontal layers. Represent a layer by its four-bit subset \(M_y\) of missing horizontal edges. All seven subsets are nonempty and must satisfy \(\sum_{y\ne0}(|M_y|-1)=r\). For any neighboring outer addresses \(y,z\) distinct from zero, compute \(P_{yz}\), the horizontal base edges whose two endpoint fibers both retain the outer edge \(yz\). Their mixed squares avoid a cycle exactly when \(P_{yz}\subset M_y\cup M_z\), with inclusion allowing equality. At address zero all base edges are absent. The generator exhausts all seven rows with these constraints, pruning only by the remaining missing-edge budget and already assigned neighbors.

| Horizontal deficit \(r\) | Ordered outer tuples | Compatible complete graphs |
|---:|---:|---:|
| 0 | 8,271,360 | 672 |
| 1 | 282,624 | 0 |
| 2 | 4,096 | 1,064 |

All emitted masks were subsequently checked for cardinality, square-freeness, the designated empty square and uniqueness. No symmetry reduction was used for this initial enumeration.

## A covering direction in arbitrary dimension

For a chosen direction \(i\) of \(Q_n\), the two frozen facets are identified with \(Q_{n-1}\). If a frozen facet has an empty square, a repair in \(i\) is impossible. Otherwise write \(K\) for the transverse edges retained in both copies and \(Z\) for the edges absent from both. With crossing-site indicators \(s_u\), the mixed-face constraints are \(s_u+s_v\le1\) for \(uv\in K\) and \(s_u+s_v\ge1\) for \(uv\in Z\). Edges with one retained copy impose no constraint.

Set \(y_u=s_u\) on even sites and \(y_v=1-s_v\) on odd sites. A \(K\)-edge now imposes \(y_u\le y_v\), while a \(Z\)-edge imposes \(y_v\le y_u\). Draw the corresponding implication arrows. A feasible choice of the \(y=1\) sites is any upward-closed set \(U\). Its crossing count is \(|O|+|U\cap E|-|U\cap O|\), writing \(E,O\) for the even and odd sites. Let \(R\) be the bipartite graph joining even \(u\) to odd \(v\) if a directed path leads from \(u\) to \(v\). For any closed \(U\), all odd neighbors of \(U\cap E\) in \(R\) belong to \(U\). Conversely, the upward closure of any \(A\subseteq E\) contains \(A\) on the even side and exactly \(N_R(A)\) on the odd side. These two bounds and the defect form of Hall's theorem give the exact maximum crossing count
\[
 |O|+\max_{A\subseteq E}(|A|-|N_R(A)|)=2^{n-1}-\nu(R).
\]
In particular, this single-direction covering optimization has a polynomial-time matching algorithm whenever the transverse facets are already covered. This does not guarantee a direction whose covering optimum preserves the original total.

## Exact moves and replay

The Python checker evaluates all 256 even-site subsets on each eligible axis in \(Q_5\). It computes their upward closures, records a maximizing mask, and independently checks that all larger masks among the 65,536 possible crossing sets fail. This independent upper check is run on all 45 initial orbits under the prescribed face stabilizer, whose 48 automorphisms permute the two face axes, permute the three complementary axes, and translate along the designated face. The closure-based direct census is also recomputed on all 1,736 labeled starts.

For a 55-edge holdout, every neutral choice can be generated by specifying its even crossing sites and choosing the exact required number of odd sites outside their \(K\)-neighbors. A recorded neutral path is checked against all 80 cube faces after every move, then transported and checked over every stabilizer symmetry. The independent single-move upper bound and the explicit length-two witness jointly prove shortest distance two. The JSON receipt gives representative bitmasks, multiplicities and paths. Slot order is direction first, then increasing low endpoint in that direction, with the first slot in the least significant bit.

Compile q5_empty55_catalog.cpp with a C++20 compiler and optimization. Run its binary, saving standard output as a temporary catalog. Run python3 -B q5_empty55_direction_moves.py CATALOG and compare the result byte-for-byte to q5_empty55_direction_paths.json. The root conjecture and higher-dimensional covering exchanges are unresolved.
