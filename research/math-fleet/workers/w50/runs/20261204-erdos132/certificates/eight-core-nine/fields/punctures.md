# Eight-point moving five-distance records 398 and 1081

Every nineteen-point board with at most nine distances containing one of these two labelled cores has at least four distances of multiplicity at most nineteen. The catalogue numbering is zero-based. The polynomial and finite-field checks below are independent of any reduction of the full Erdős 132 statement to such cores.

## Recovering the real chart

Use the plane with squared norm (x^2+xy+y^2). In the order used by `moving-124-polynomials.js`, the five lengths are (1-3t+3t^2, 1+3t^2, 1, 3t^2, 1+3t+3t^2). Each board consists of eight of the nine sums of a vertex of the triangle with vertices (0,0), (1,0), (0,1) and a vertex of the triangle with vertices (0,0), (t,t), (−t,2t). The pin and color permutations in `punctured-triangular-chart.js` check all 28 labels exactly.

Write (1,x_1,x_2,x_3,x_4) for the normalized catalogue distances. For 398 take (t=(x_4-1)/(6x_2)) and rescale the distances by (1/x_2). For 1081 take (t=(x_4-x_3)/6) directly. Substitution of these expressions in the three equations of their respective `solutions8.json` Gröbner bases recovers all five chart lengths in the listed color permutation. The divisor (x_2) is positive on a genuine board. Complete distance matrices determine planar realizations up to isometry. Roots making an old length zero or making two old lengths coincide belong to smaller signatures.

## Enumerating observers

A new observer having three equal spokes lies at the circumcenter of three distinct pins. Otherwise its fresh spokes occur in groups of size at most two. With four fresh distances available, enumerate intersections of two old circles, one old circle and one repeated-spoke bisector, or two different repeated-spoke bisectors. If there is one old spoke and no repeat, seven distinct fresh values exceed the budget. If there are no old spokes and all supporting bisectors are identical, all eight pins are reflected in pairs about that line. The verifier enumerates all 105 perfect matchings. A common perpendicular bisector requires all direction determinants and all signed midpoint offsets to vanish. Their joint gcd has no genuine root in either chart. The only residual polynomial is (t), where the core collapses.

For all 2,254 descriptors the exact squared spokes take the form ((A_i+B_i\sqrt H)/D^2). Generic matches follow by coefficient comparison or exact polynomial square root. Any additional equality forces the vanishing of the quadratic norm of the difference. Splitting polynomial supports with gcd tests and counting equivalence classes gives an overestimate for both roots together. The factor checker uses Gauss's lemma and signed-divisor interpolation when a support has degree above four. On each resulting number field the exact fiber verifier checks all eligible modular identifications before the palette-bounded search counts distances. A selected simple root is enough because the verification is algebraic in the primitive element and covers every characteristic-zero embedding. The rational generic banks are also graded at every root where two different intersite distance polynomials could coincide.

| Catalogue row | Generic bank, including eight pins | Generic maximum | Generic pair-collision carriers | Exceptional number fields | Parameters reaching nineteen | Minimum rare distances |
| --- | ---: | ---: | ---: | ---: | --- | ---: |
| 398 | 41 | 12 | 2,086 | 438 | ±1/2, ±2/3, −1/6, −2 | 4 |
| 1081 | 37 | 12 | 1,026 | 395 | ±1/2, ±2/3 | 5 |

Every parameter where the generic bank reaches nineteen also belongs to the exceptional field list, which treats all specialized observers and verifies site injectivity. The resulting physical upper bound is 21 points for both families. The raw generic-bank overestimate may count coalescing rows at those exceptional roots.

## Replay

Use the `seven-distances/fourteen` directory of catalogue commit `8c970143bd3ad3daa185e199a86cc5b365028025` as the first argument to `node puncture-grades.js`, followed by 398 or 1081. The command compares the regenerated projection, generic grades and all numbered field receipt chunks against the checked-in JSON files. These are exact JavaScript calculations. The root Lean proof remains open.
