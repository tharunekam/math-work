# Two configurations of 133 planes forbid every additional 13-plane

Let H be either of the two translation orbits of 13-subsets in [the complete cyclic examples](../README.md). Let X be **any** Steiner triple system on these 133 points in which every member of H is closed. Then its full set of closed 13-point subsystems is exactly H. The operation may be asymmetric. Its restriction to each designated plane and the multiplication on all remaining pairs are arbitrary subject to the Steiner laws.

Consequently a (133,3,13) geometry cannot contain either of these two configurations of subsets. They each contain precisely 1/11 of the noncollinear triples that would have to generate 13 points in a solution. The result enlarges the [independent four-state family](../independent-pasch-switches/README.md) to every legal local filling and every completion on the residual pairs.

## Independent freedoms in a complete Steiner table

Each marked plane meets the other 132 in 12 empty sets, 102 singletons and 18 three-point intersections, giving nine distinct mandatory physical lines. Exhausting the exact covers of the other 51 internal pairs gives **24** possible labeled STS(13) fillings. They comprise 22 copies of the eight-Pasch type and two of the thirteen-Pasch type. This is true in both support configurations. The planes meet only in points or mandatory lines, so the 24 fillings at the 133 locations can be selected independently.

Exactly 798 point pairs belong to no marked plane. Their possible physical lines are precisely the 931 triangles of the residual pair graph. If a third point for a residual pair shared a marked plane with one endpoint, closure would put the other endpoint in that plane too. Conversely, any triangle decomposition of the residual graph combines with any of the 24^133 local choices to give a complete Steiner table. Each support configuration has at least the four distinct explicit residual decompositions supplied by the [base generators](../systems.json).

## Exhausting every possible additional plane

Any additional 13-point Steiner subsystem Q must meet each H-plane in a singleton, a line or the empty set. A proper subalgebra of an STS(13) has at most six points and any nontrivial proper subalgebra with at least two points is a line. Thus any noncollinear triple in Q is outside every marked plane. Translation permutes the family of all possible operations; normalization leaves 2,602 possible seed triples per support configuration.

For each seed, the verifier stores a 24-bit domain at each local plane. On the residual pairs it independently permits every available third point. The latter relaxation contains every genuine global triangle decomposition. Whenever all remaining states assign the same third to two generated points, adjoin it. If four generated points enter a marked plane, or the closure passes thirteen, the seed cannot generate an additional plane. Otherwise branch on one unsettled product, partitioning the corresponding domain by its value. When all remaining products stay in the generated set, it is closed. This search uses no assumptions about an automorphism group of X. Since each noncollinear triple in an STS(13) generates that entire subsystem, the test covers every proposed Q.

| Fixed plane set | Normalized outside seeds | Search nodes | Largest single search | Additional 13-planes |
|---|---:|---:|---:|---:|
| First | 2,602 | 845,001 | 1,301 | 0 |
| Second | 2,602 | 848,133 | 1,407 | 0 |

The [standalone checker](verify.cjs) computes the two exact-cover lists, residual triangle lists, all branch outcomes, incidence automorphism groups and counts below. The [receipt](receipt.json) gives all numerical readbacks.

## Counting complete systems without point symmetry

For each H, individualizing 0 and 1 in the point–plane incidence graph splits all 266 vertices by canonical color refinement. Trying the image of 1 after normalizing the image of 0 verifies that the point stabilizer consists exactly of multipliers {1,30,102} for the first family and {1,11,121} for the second. Thus the incidence group has order 399. Its commutator subgroup is the full cyclic translation group, since the difference of a nonidentity multiplier and 1 is invertible modulo 133. An isomorphism between the two incidence structures would therefore normalize their regular cyclic groups and be affine. None of the 108 unit multipliers maps one base plane into the other's translation orbit. The two configurations are nonisomorphic.

The four displayed residual decompositions for each H are individually invariant under its incidence group, and distinct. Because H is the intrinsic set of **all** closed 13-point subsets, any isomorphism between completions preserves H and induces one of the verified affine incidence maps. On local fillings at a fixed plane an order-three stabilizer element fixes 3 of the 24 states. A translation preserves state labels in translated coordinates. Therefore the exact number of isomorphism classes for **each fixed displayed residual decomposition** is

```
(24^133 + 6·24^19 + 18·24^7 + 108·24 + 266·3·24^44)/399.
```

For a nontranslation affine element there is one fixed plane location and 44 three-cycles on plane locations. Its fixed location admits three invariant fillings, and each three-cycle admits 24 initial choices. The four translation contributions follow from the gcd of its displacement with 133.

Over the eight displayed residual decompositions the exact number of pairwise nonisomorphic complete systems is

```
74167260684736724936629634655372138884469460922707284308945643204930400503630806717282871691237271155458668188757807195399424319295511483799837686277399549583291154161508403924442880
```

Other residual triangle decompositions, if used, remain within the universal plane-inventory obstruction; they are outside this particular count. The unrestricted existence problem is still open.
