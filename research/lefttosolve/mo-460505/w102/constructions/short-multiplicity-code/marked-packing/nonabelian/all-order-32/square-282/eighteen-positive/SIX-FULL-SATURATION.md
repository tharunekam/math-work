# The positive signed support of size eighteen must span all seven dimensions

In the regular ternary ambient construction with the weight-twelve pivot and nonpivot histogram (13,0,21,5), the thirteen weight-one marks and five weight-four marks span the entire seven-dimensional vector space. Call the former lights, the latter maxima, and the 21 weight-three marks heavies.

The earlier signed code argument gives rank six or seven. There are ten distinct pair planes through pairs of maxima, no plane contains three of the maxima, and six, seven or eight of the ten pair planes are fully signed. A fully signed pair plane contains its two maxima and two lights. The finite projection and pivot arguments in EIGHT-FULL-PAIRS.md and SEVEN-FULL-PAIRS.md exclude signed rank six for eight and seven fully signed pair planes. Here is an incidence proof for the remaining case of exactly six. It also applies to any proper hyperplane containing the signed rays, independently of the position of the pivot.

## Equality of light incidences

A maximum has 36 distinct nonpivot neighbours among the 38 other marks, hence exactly two omissions. There are 65 possible maximum–light pairs, and at most ten can be missed. Let A count their adjacencies. Count A first by light–plane incidences. The thirteen lights each lie on three nonpivot planes, for 39 incidences. A plane with one maximum supplies one maximum neighbour per light; a plane with two supplies one additional neighbour per light. Exactly six pair planes have two lights. Each other pair plane has at most one. Therefore
```
55 ≤ A ≤ 39 + 6·2 + 4·1 = 55.
```
Consequently all 39 light–plane incidences are on planes containing a maximum, each of the four other pair planes contains one light and one heavy, and every omission at every maximum is a light. In particular each heavy joins all five maxima. Since each heavy has 27 different neighbours and there are only five maxima and twenty other heavies, **every heavy joins at least two lights**.

## A hyperplane contradiction

Suppose a projective hyperplane H contains all eighteen signed marks. Write t for its number of heavies, p for the number of nonpivot host planes contained in H, q for the number of pivot host planes contained in H and e for the indicator that the pivot belongs to H. Each maximum-pair plane contains at least three signed marks. The marks form a cap, so three of them span their plane; all ten pair planes are contained in H.

The t interior heavies meet at least 2t light–heavy edges. Every such edge is carried by a plane containing a maximum, because its light endpoint lies only on those planes. The maximum and the two endpoints are distinct, noncollinear points of H. Thus the entire plane lies in H. The ten pair planes supply exactly four light–heavy edges. Each other internal plane supplies at most two: a plane with a light contains a maximum, leaving at most three slots for lights and heavies, and the maximum number of mixed pairs among three slots is two. Consequently
```
2t ≤ 4+2(p−10),       p ≥ t+8.
```
The exact hyperplane weight identity is
```
33+3t+12e = 3(p+q+8),       p+q = t+3+4e ≤ t+7.
```
These inequalities contradict each other. Thus the case of six fully signed pair planes has full signed rank seven without any coordinate enumeration. Combining the three cases proves the asserted full rank.

## Necessary geometry of the six-pair configurations in rank seven

There are 72 nonpivot planes in total, since their four incidences sum to three times the weight 96. Of them ten carry two maxima, 40 carry one (the maxima have 60 total incidences), and the remaining 22 carry only heavies. A heavy on k two-maximum planes uses 5−k different planes for its five maximum neighbours. Exactly 4+k of its nine planes therefore contain only heavies. The four mixed pair planes give four incidences of this k parameter across all heavies.

Write n_s for the number of the 40 one-maximum planes with s lights, for 0≤s≤3. Then Σn_s=40 and Σs n_s=23. Set u=n_2+3n_3. There are 6+u light–light edges, 50−2u light–heavy edges, and 206+u heavy–heavy edges. To check these numbers, the lights have 117 neighbour incidences, 55 of which are with maxima, and the heavies have 567, 105 of which are with maxima. Thus 0≤u≤4 and only 4−u of the 210 heavy pairs can be missing. A heavy with d omitted heavy neighbours has precisely 2+d light neighbours.

The 26-point subcap of maxima and heavies contains 22+n_0 actual fully marked planes. Every further coplanar four-set in that subcap forces at least three of the 4−u missing heavy edges. Indeed, in a plane each of the three pairings of its four cap points has two secants that meet at another point. If both pairs are joined, this ordinary point lies in both unique host planes, forcing the planes to coincide by ordinary-point ownership. Thus at least one edge of each of the three pairings is omitted. Picking one omitted edge per pairing produces either a three-edge star or a triangle. A star determines all four endpoints. A triangle determines its plane, which contains at most four cap points in PG(2,3). Hence the number of additional coplanar four-sets is at most binomial(4−u,3). For u≥2 every coplanar four-set in the dense subcap is an actual host.

| n₀ | n₁ | n₂ | n₃ | Missing heavy pairs | Actual planes on the 26-point subcap | Upper bound on additional coplanar four-sets |
|---:|---:|---:|---:|---:|---:|---:|
| 17 | 23 | 0 | 0 | 4 | 39 | 4 |
| 18 | 21 | 1 | 0 | 3 | 40 | 1 |
| 19 | 19 | 2 | 0 | 2 | 41 | 0 |
| 19 | 20 | 0 | 1 | 1 | 41 | 0 |
| 20 | 17 | 3 | 0 | 1 | 42 | 0 |
| 20 | 18 | 1 | 1 | 0 | 42 | 0 |
| 21 | 15 | 4 | 0 | 0 | 43 | 0 |

This conclusion concerns the named conditional histogram. It leaves rank-seven realizability and the registered problem open. The accompanying stock Lean module proves the numerical equality and hyperplane contradiction from the stated incidence counts. The geometric justifications linking those counts to a model are given above.
