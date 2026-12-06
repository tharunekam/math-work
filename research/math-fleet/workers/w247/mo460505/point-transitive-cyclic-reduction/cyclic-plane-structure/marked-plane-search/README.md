# No regular cyclic or point-transitive (133,3,13) geometry

Suppose every noncollinear triple in a Steiner triple system on 133 points spans a closed Steiner system of order thirteen. Then its automorphism group is intransitive. More precisely, the only still possible full groups are the trivial group and the cyclic groups of orders 3, 7, 11 and 19. In particular it has at least seven point orbits. This is a nonexistence theorem for the point-transitive case. The unrestricted existence question remains open.

The earlier MO-460505 work had already established this exclusion with a different finite enumeration and 32 independently replayed terminal witnesses. The census below supplies a second calculation. [Original cyclic proof and independent review](https://github.com/tharunekam/math-work/blob/e7527f9a7b4f39be776c1dd2652918777c7aaa06/research/lefttosolve/mo-460505/cyclic/INDEPENDENT_REVIEW.md)

## From transitivity to a normalized local plane

The [automorphism-rigidity theorem](../../../automorphism-rigidity/README.md) proves that the full automorphism group has square-free order. A transitive group has both 7 and 19 as divisors of its order. Groups of square-free order are solvable, so Hall's theorem provides a subgroup of order 133. Neither prime divides the other minus one, and the subgroup is cyclic. Elements of orders 7 and 19 each have no fixed points, so this cyclic subgroup acts regularly.

Identify points with Z/133. A [previous complete finite calculation](../../seven-element-cosets/README.md) proves that every plane contains at most three points from any coset of its subgroup of order seven. The [cyclic-plane-structure argument](../README.md) shows that the three unordered internal directions of that subgroup have distinct, pairwise nonopposite destination cosets modulo 19. Doubling cycles the three directions, and the product of the three successive destination ratios is one. At least one ratio is a quadratic residue. After a cyclic coordinate automorphism, the physical triples through 0,19 and 0,38 have third points v,w with v=1 modulo 19 and w one of the eight nontrivial quadratic residues modulo 19. A further coordinate automorphism of multiplier 20 pairs (v,w) with (20v+19,20w+38). The 392 choices reduce to the 200 explicit inputs checked here. The three points 0,19,38 are noncollinear and must span a 13-plane P.

## Why the finite search covers every P

For any physical translation line class, its six directed differences are distinct, and all 22 such sextuples partition the nonzero residues. In P each class occurs 0, 1 or 3 times, since the corresponding directed pair counts equal the sizes of intersections of distinct planes P and P+d. A binary autocorrelation argument over the quotient C19 excludes occurrence of all 22 classes: it would force the odd-sized P to have odd intersection with each of nineteen fibers. Consequently at least three line classes occur three times.

For a thrice-repeated class its three offsets themselves form a physical line, by closure of the three-point plane intersection. This operation on the repeated translation classes is an involution. Fixed classes give three translates on the six points of L+L; paired classes give a nine-point, three-by-three translation grid. The progression 0,19,38 already gives one fixed class. The plane must therefore contain, disjoint in its lists of physical lines, either one additional translation grid or two additional configurations of the fixed-class type.

There are two Steiner systems of order 13 up to isomorphism. Their automorphism groups give 260 and 40 orbits of ordered noncollinear triples. The verifier derives all 300 markings, 260 self-translate patterns and 13 grid patterns per local type directly from the two tables. Using the anchor 0,19,38 and the two known physical rows it row-reduces necessary linear constraints separately over F7 and F19. Equal numeric differences must have equal translated third-point displacements, intersections with a translate must be closed, and known partial products of two Steiner point involutions can only have cycle lengths 2, 3 or 5. The latter restriction is the [local physical-line result](../../../eight-lifts-on-four-directions/physical-line-parity/README.md), checked on the two local Steiner systems. A grid contributes four rectangle equations. Each fixed-class pattern contributes the three midpoint equations. Every remaining free prime-field coordinate is enumerated. The Chinese remainder theorem combines them into all residual candidate labelings in Z/133. Duplicate points and incompatible cyclic products are rejected.

## Complete receipt

The original [standalone verifier](verify.cjs) and forty immutable five-input files in [receipts](receipts) give the following aggregate. [aggregate.cjs](aggregate.cjs) checks coverage against the actual 200 normalized input pairs, validates the 300 marked local templates in each case, and recomputes [the aggregate record](aggregate.json).

| Quantity | Count |
|---|---:|
| Normalized pairs | 200 |
| Marked local types checked | 60,000 |
| Markings passing base propagation | 43,893 |
| Extra grid patterns passing linear arithmetic | 170,831 |
| Pairs of extra self-translate patterns passing linear arithmetic | 2,250,754 |
| Completed prime-coordinate combinations inspected | 2,363,136,545 |
| Compatible full physical coordinate assignments | 0 |
| Surviving planes | 0 |
| Unresolved computation cutoffs | 0 |

The planted positive control in the verifier uses a separately explicit closed STS(13) inside a full cyclic Steiner system on 133 points, frees one of its coordinates, and recovers the unique closed assignment when the global seven-coset condition is relaxed for that control. The computation above uses exact integer operations and finite field row reduction. The complete geometric exclusion currently has this reproducible finite proof. The independent hosted replay and the separately staged Lean subtheorems have their own verification statuses.

Run `node aggregate.cjs` to check the durable receipts, or `node verify.cjs` for the complete direct enumeration. The standalone verifier also accepts start-inclusive and end-exclusive indices. The hosted full replay is a separate check.
