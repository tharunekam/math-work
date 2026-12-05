# Eight signed lifts must frequently have eight different direction supports

In any full balanced (133,3,13) geometry, some root has at least **8,580** noncoplanar triples of directions for which the eight signed endpoint planes have eight distinct projections. The same lower bound holds for the mean number of such triples across the 133 roots. At every root at least **13,174** noncoplanar direction triples have six or more distinct projected endpoint planes. These are necessary density targets for positive gluing.

Fix a root c. Of the 45,760 direction triples, exactly 42,900 are noncollinear in its direction design. Each noncollinear triple has eight distinct physical endpoint planes, one per choice of the three endpoint signs; let b(U) count equal-projection pairs among these planes. Each occupied projected support has at most two lifts, so these pairs are disjoint and the number of distinct projected planes at U is exactly 8−b(U).

Each doubled support is a set of thirteen directions with twenty-six intrinsic triples lying in rooted blocks. Its other 260 triples are noncollinear in the full direction design. Indeed, a rooted plane containing the directions of three selected points meets the lifted plane in a full physical line. Therefore the sum of b(U) over the 42,900 triples is exactly 260d, where d counts all doubled thirteen-direction supports at c. Our earlier projected-support-lower-bounds argument gives d≤343 at every root and mean d≤132 across roots. Hence every root has at least 42,900−floor(260·343/3)=13,174 triples with b≤2. Summing the bound on triples with b≥1 across roots gives mean at least 42,900−260·132=8,580 with completely distinct projections. At a root with d≤132 at least 25,740 triples have seven or more distinct projections, and at least 31,460 have six or more. The average number of distinct projected endpoint planes per noncollinear triple, over roots and triples, is at least 7.2.

## Counts by Hamming distance

Write d0,d1,d3 for doubled supports whose physical lifts agree at zero, one, or three directions. Three agreeing endpoints form a line. For any noncollinear triple U contained in a doubled support, its two signed triples differ at exactly the number of directions of U outside this agreement set.

| Agreement in the two planes | Hamming distance 1 | Hamming distance 2 | Hamming distance 3 |
|---|---:|---:|---:|
| No agreeing point | 0 | 0 | 260 |
| One agreeing point | 0 | 60 | 200 |
| Three agreeing collinear points | 30 | 120 | 110 |

At one agreeing point, 60 noncollinear triples pass through it because six of the 66 pairs of other points form lines through it. At one agreeing line the 30 triples containing exactly two of its points are all noncollinear; among the 135 candidate triples containing one of its points, fifteen are lines. Of the 120 triples entirely outside the line, ten are lines. These arguments require only the Steiner system on thirteen points.

Consequently the numbers of collisions at the three Hamming distances are exactly 30d3, 60d1+120d3, and 260d0+200d1+110d3. The earlier antipodal-line counting gives 26d0+20d1+10d3≤3432 at every root and mean left side at most 1320. Optimizing the three integer expressions at budget 3432 gives the following counts among the 42,900 triples at **every** root. At least 32,610 have no collision between sign choices differing in one coordinate; at least 1,740 have none between choices differing in two; at least 5,170 have none between antipodal choices. The three bounds concern separate properties. At some root the corresponding lower bounds are 38,940, 27,060, and 28,380, all simultaneously, because its charge budget is at most 1320. The average bounds follow as well using the respective linear ratios 3, 12, and 11 to the charge budget.

The finite checker enumerates all noncollinear triples and all possible empty, one-point or line agreement sets in every one of the sixty normalized charts in the sibling canonical-direction-matchings atlas. It independently maximizes each integer expression under the two stated charge budgets. Run `node verify.mjs` to reproduce counts.json.
