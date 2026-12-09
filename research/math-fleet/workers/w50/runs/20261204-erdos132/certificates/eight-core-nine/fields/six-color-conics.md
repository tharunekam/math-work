# Nineteen-point extensions of four flexible six-distance octads

A planar nineteen-site configuration containing any of catalogue rows 788, 858, 913 or 1235, with at most nine distances altogether, has at least four distances of multiplicity at most nineteen. Row 858 has at least five. This is a finite, exact JavaScript certificate. It is one step in the ordinary-mathematics reduction and does not constitute a Lean proof of the root theorem.

| Row | Generic rational outsider sites | Generic maximum with rational outsiders | Nonrational conjugate pairs | Distinct exceptional fields | Parameters at which the upper search reaches 19 | Minimum number of rare distance classes |
| --- | ---: | ---: | ---: | ---: | --- | ---: |
| 788 | 33 | 10 | 0 | 288 | −12, −20 | 4 |
| 858 | 25 | 12 | 18 | 248 | 5/12, 7/6, −1/12, −5/6 | 5 |
| 913 | 20 | 12 | 0 | 388 | 11/3, 2, 20/3, 4/3, −1/3, −10/3 | 4 |
| 1235 | 24 | 12 | 0 | 254 | 1/6, 0, −1, −7/3 | 4 |

## Real coverage

Let the six normalized squared distances be \(1,x_1,\ldots,x_5\) as in the input catalogue. In row order, the chart parameter is \(x_4-3x_5\), \(x_2-x_5/3\), \(x_4-x_5/3\), or \(x_4-4x_5/3\). Substitution in the catalogue conics gives the six polynomials in the shared conic-charts.js. Every real solution is recovered with these linear formulas. The chart checks all pairwise squared distances in the metric \(3x^2+y^2\) against the original normalized ratios. Once nonzero old lengths are fixed, the complete matrix determines the core up to similarity. The formulas for these four records have constant nonzero similarity denominators in their original length list. The polynomial chart coordinates have no common vanishing factor and include the origin, so their first old length cannot vanish at a genuine real parameter.

## Single-observer projection

Each outsider has either three equal spokes, determining a circumcenter, or at least two old spokes. Indeed, three new distances account for at most six of its eight spokes when none occurs three times. Each old-circle pair produces at most two roots. The shared observer-projection.js enumerates all such descriptors and eliminates the square root by exact polynomial norms. On a failure of a generic equality count it computes the finite support of possible additional coincidences. Genuine core parameters never annihilate a base length. Circumcenter determinant zeros are included as additional specializations.

Rational generic observers are normalized coordinatewise and explored with all of their mutual distances. At a frontier that introduces too many colors, any filling board at a special parameter must make one of the first four new labels equal to an old label or an earlier new one. The rational collision support records these events. The only record with an irreducibly quadratic generic observer is 858.

## Nonsquare observer pairs

Write a pair as \(m\pm(u,v)\sqrt H/d\) with rational-function midpoint \(m\). Store the midpoint, the slope of its nonzero direction, and \(H\) times the square of the pivot divided by \(d^2\). This canonical representation retains both possible sites even if a specialization makes them coincide. For each squared spoke, form its primitive linear or irreducible quadratic minimal polynomial over \(\mathbb Q(t)\). Two labels can meet only when the resultant vanishes. Treating conjugate labels as the same when testing necessary conditions gives an upper bound.

All eighteen pairs have three *distinct* fresh minimal polynomials. Off their mutual and old-label resultants, any board containing one of them has its three fresh slots exhausted. Every fresh spoke of another site must meet one of these three classes or an old class. For a single extra label we take the union of the pairwise resultant zero sets. For all the labels of an observer we take their intersection by gcd. A site known identically to meet these necessary conditions contributes its full weight of one or two. All other supports are split into pairwise coprime factors, and points with support containing each such factor are counted with the same weights.

For every one of the eighteen pairs the generic upper bound is three outsiders, including both members of the pair. No additional coprime support on which its three classes remain separated has eleven possible outsiders. The remaining 100 nonconstant self-palette degeneration supports have degree at most six. We pass all of them to the full number-field grader.

## Field verification and replay

The field driver splits all three sources of support together by gcd and then factors each remaining polynomial over the rationals. Across these four families all the resulting coprime pieces have degree at most four. The number-field driver recovers square classes in a quadratic residue extension, rechecks every eligible generator coincidence in characteristic zero, and explores boards through cardinality nineteen. The check also rejects any spurious collapse of a triangle or tangency. Every physical board injects into the resulting residue sites for a common specialization. A residue distance can merge physical labels, and its pair count then bounds from above the count of each preimage. Different rare residue labels yield different rare physical labels.

Run Node.js on verify-six-color-conics.js with the catalogue's seven-distances/fourteen folder and the row identifier as its two arguments. The driver recalculates the polynomial projections, all candidate fibers, and all numbered field receipt chunks. Each JSON chunk contains the defining polynomial, the chosen prime and root, Gram basis, number of eligible outside sites, exact-lift counts and the nineteen-site histogram entry. The catalogue commit is 8c970143bd3ad3daa185e199a86cc5b365028025.
