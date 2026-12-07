# Exact eleven-point one-hole bound

Every admissible eleven-point template with one hole has at most 93 ordinary triples. The preceding cap was 94. A hypothetical size-94 template has ordinary degrees at least 27 at the three hole vertices and at least 25 at the eight others by the ten-point caps 67 (no holes) and 69 (one hole). Their baseline sum is 281 and the true degree sum is 282. When the surplus lies outside the hole, the earlier marked94-hole packet excludes it. Here the hole is {a,b,c} with degrees 28,27,27 in that order and all eight outsiders have degree 25.

Delete either b or c. Each resulting E67/H0 ten-point graph has degrees 20 nine times and 21 once by the E48-to-E67 exclusion. Thus at b and c the nonnegative deficits, defined by δ_uv = degree(v)−20−c_uv, have sum 1. In particular c_bc=7−δ_bc, c_ab=8−δ_ba and c_ac=8−δ_ca. We denote the latter deficits by δ_ab and δ_ac respectively. The unique hole abc contributes no ordinary edge. Inclusion–exclusion gives 35−δ_bc−δ_ab−δ_ac ordinary edges on the eight outsiders. The eight-point cap is 34. Up to swapping b,c the exhaustive possibilities for (δ_bc,δ_ab,δ_ac) are (1,0,0), (0,1,0), (0,1,1).

Restore a to the eight-point base. The nine-point child has 47−δ_bc edges. At each old vertex j its degree is 16+δ_bj+δ_cj−1[{b,c,j} nonordinary]. Exactly 1+δ_bc of these eight triples are nonordinary. The deficits δ_bj and δ_cj form unit vectors or zero according to the remaining deficit budgets at b and c. The primary search generates all these labelled degree sequences. A separate search tests their sorted forms directly.

The three possible edge-count transitions and outside degree sequences are

| Eight to nine | Sorted ordinary degrees on the eight outsiders |
| --- | --- |
| 34 to 46 | 15 twice and 16 six times |
| 34 to 47 | 16 eight times, or one 15, six 16s and one 17 |
| 33 to 47 | one 15 and seven 16s |

Every parent and child is hole-free. The established roster consists of four E34 and 195 E33 ordinary parent isomorphism types. All parent orientations, including singleton and empty rows, and all 3^8 incoming/outgoing/blank attachments are searched. Both implementations find 457 parent orientations and 2,998,377 attachments. Exactly 185,880 have the requested edge count and 7,714 of those are tetrahedron-free. None has a required degree sequence. All 199 per-parent comparisons agree.

Combining this exclusion with the separate low-hole bound for the outside-surplus case proves E11(H=1)≤93. An exact Lean combinatorial proof remains pending. The upper bound E11(H=0)≤92 and E11(H=2,3)≤95,96 remain available from the previous low-endpoint packet. At E127/H3 on twelve vertices these caps force signed degree at least 31 at each vertex, with exact equality by the sum. A vertex on three holes would leave E93/H0 and a vertex on two would leave E94/H1. The remaining three-disjoint-hole case is excluded by the complete normalized twelve-row census. Hence E12(H=3)≤126. For a single twelve-point hole, summing over deletions gives 9E≤3·92+9·93=1113 and therefore E≤123.
