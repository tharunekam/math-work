# Cyclic order ten cannot coexist with six fixed points of its order-five subgroup

In a 2-(66,6,1) design admitting C10, its order-five subgroup fixes precisely one point. This theorem excludes the entire other fixed-point case, allowing all actions of the commuting involution on the six fixed points.

Let F=C5, and suppose its fixed points form a block P. The fixed-point argument in FULL-GROUP-CLASSIFICATION.md shows that the twelve exterior F-orbits have two home fibers per point of P and the commuting involution h stabilizes none of them. The sixty exterior points therefore form six regular C10-orbits. Coordinates within a regular orbit are in Z10. Its two F-fibers are the even and odd coordinates.

For a point p fixed by h its two home F-fibers form one regular C10-orbit. At a transposed pair p,p' of points of P, the four home fibers occupy two C10-orbits; p gets one fiber of each and p' gets the other two. Such pairs therefore select a matching among the six regular layers. This covers zero, one, two, or three disjoint matched pairs; the other home points are fixed.

The twelve home blocks and P leave sixty ordinary blocks meeting P, each with five regular points. None can be h-stable since h fixes no exterior point. Thus they have six full orbits. A fixed home point contributes one representative meeting every other regular layer once. Its two five-sets of remaining F-fibers must be exchanged by h, with one fiber from each of the five other regular layers in each set. A transposed pair of home points contributes two representatives. Measured at one of the two points, they partition the ten remaining F-fibers into two five-sets. Their two layer-count rows sum to one in both home layers of this pair and to two in the other four, and both rows sum to five. These count conditions are retained even when they overcount possible coordinates.

Each regular h-pair must lie on a short all-regular block, because its unique block is h-stable. An h-stable block has three such pairs, from three distinct regular layers; including two from one layer would repeat that internal pair orbit. Precisely two block orbits of length five partition the six layers into two triples. Relabel as {0,1,2},{3,4,5} and independently translate each layer so its h-pair in the chosen short representative is {0,5}. The remaining sixty all-regular blocks have six full representatives.

The resulting twelve ordinary rows comprise six all-regular rows of size six and six mixed rows of regular size five. In each regular column the mixed multiplicities sum to five, because each exterior point has five still-uncovered incidences with P. Every point in that layer thus has one home block, one h-short block, five mixed ordinary blocks and six pure ordinary blocks. The six pure entries in the column sum to six. Its two internal differences still to be covered are the undirected classes 1 and 3: home F-cosets use 2 and 4 and the short h-pair uses 5. No ordinary cell can contain three points, since any three include two of the same parity whose difference is already used. Hence exactly two cells in each column are doubles. Full ordinary scalar products of different columns are eight within one of the two short layer triples, and ten across the triples.

## Numerical and coordinate enumeration

The verifier tries every home matching up to the 72 layer permutations preserving the pair of short triples. It enumerates every allowed complementary pair of mixed rows for each transposition. Write v_c for column c of the unknown six pure rows minus the all-ones vector. Then its squared norm is twice the number of pure doubles required in that column, and its scalar products with other columns are the residual target scalar products minus six. Nonnegativity of norms and the pairwise Cauchy–Schwarz inequalities safely discard some mixed profiles. Every remaining pure vector is tried with its specified number of doubles. Within equal previous row prefixes the current values are sorted; this just selects the order of the six indistinguishable pure representatives.

| Transposed pairs on P | Home matching classes | Unfiltered mixed choices | After norm bounds | Mixed classes | Mixed classes admitting pure rows | Complete matrix classes |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 1 | 1 | 1 | 1 | 1 | 1 |
| 1 | 2 | 70 | 26 | 7 | 2 | 2 |
| 2 | 3 | 3,675 | 328 | 70 | 4 | 8 |
| 3 | 2 | 85,750 | 957 | 111 | 5 | 10 |

There are ten distinct matrices in the union. In each column either assignment of the differences 1 and 3 to its two doubles is tried. If two doubles in the same row in different columns had the same undirected difference, their cross rectangle would repeat a difference, so this choice is discarded. Up to translation every remaining double is {0,1} or {0,3}.

For a fixed layer order, the first layer has origin zero in all occupied rows, by choosing representatives. When a new layer enters a row not previously occupied, the origin can again be set to zero. Across the two short triples each cross target consists of all ten differences. Within either triple the target omits 0 and 5. For the first new layer from the other triple, simultaneous translation of all three layers of that short block allows one occupied relative shift to be zero. For a further layer of an already used short triple, an independent translation by 5 preserves its short pair, so one occupied relative shift need range only from 0 to 4. The search tries every remaining cell origin in Z10. It accepts a stage only if every preceding layer's difference mask is filled exactly once.

The complete search over all ten matrices and all 14,784 anchor cases has 76,585,096 origin-assignment nodes. It finds 1,171,888 consistent three-layer placements and 65,748 four-layer placements. None extends to a fifth layer. This contradiction already uses the regular point-pair requirements, before attaching the labels of P or any extra parity restrictions from the two home fibers.

Run `node verify.mjs matrices` to reconstruct the ten matrices, `node verify.mjs INDEX` to replay the complete coordinate shard for index 0 through 9, and `node verify.mjs report` to check the ten archived raw files. The full regular-to-regular search is uncapped.

