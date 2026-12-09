# Twelve points with six distances force two rare distances through order twenty-two

Let A contain twelve distinct planar points with at most six distances. If 19 ≤ |A| ≤ 22, at least two distances in A occur between one and |A| unordered pairs. Every extension with at most ten distances and at least nineteen points has at least four rare distances.

## Completeness

[Theorem 28 of Amit and Claude](https://hexagonmath.org/2610.00534v3) gives fifteen twelve-point similarity classes with at most six distances. The normalized squared-distance palettes and vertex degree profiles, ordered by increasing length, distinguish the eleven triangular-lattice witnesses in triangular-cores.json. They account for the unique five-distance class and all ten six-distance lattice classes. We also test all four polygon classes named in the theorem.

If no three spokes to the core agree, an external observer has at least 12−2(k−s) old spokes when the core has s distances and the full set has k. For s≥5 and k≤10 this forces two old spokes. If three spokes agree, the observer is a circumcenter. Given two lattice pins P and Q, set (u,v)=Q−P in triangular coordinates and S=u²+uv+v². The vector J=(−u−2v,2u+v) is perpendicular to Q−P and has squared norm 3S. For old squared radii f,g put h=f−g+S. Both solutions, when real, are P+(3h(Q−P) ± sqrt(3(4Sf−h²)) J)/(6S). A negative radicand gives no solution. The checker verifies both circle equations at every constructed point. For each noncollinear pinned triple it also recovers the rational circumcenter by solving the two linear equations. Distances between candidates are compared by their coefficients at distinct squarefree radicals, which are linearly independent over the rationals. All single-site lattice candidates retained by the nine- and ten-distance filters happen to be rational.

For the four polygon templates, an observer away from the center has a repeated spoke since at least eleven rim points use at most ten distances. Its line from the center is a symmetry axis of the full regular polygon, even when a ring vertex is missing. At least three rim sites use old spokes because at most four new lengths meet the rim at at most two points each. Two distinct old lengths recover the signed axial radius. The real cyclotomic checker tests the entire spectrum to the core. It also considers the center and missing vertices. For the regular 12-gon, punctured 13-gon, centered punctured 12-gon and centered 11-gon, respectively, the largest extensions have 17,14,17,12 points at nine distances and 18,14,18,12 points at ten.

## Pair frequencies

Each program traverses all subsets of eligible candidates in increasing index order, retaining exactly those with a small enough full palette. The frequencies include outsider-to-outsider pairs. The table gives counts with a marked core in its specified placement. Counts need not be counts of unique similarity classes.

| Distance cap | Sites | Marked boards | Fewest rare distances | Least peak multiplicity |
| ---: | ---: | ---: | ---: | ---: |
| 9 | 19 | 2214 | 4 | 34 |
| 9 | 20 | 483 | 5 | 39 |
| 9 | 21 | 43 | 5 | 45 |
| 10 | 19 | 162573 | 4 | 30 |
| 10 | 20 | 123707 | 5 | 34 |
| 10 | 21 | 65834 | 5 | 39 |
| 10 | 22 | 23311 | 5 | 44 |
| 10 | 23 | 4949 | 5 | 49 |
| 10 | 24 | 478 | 5 | 54 |

At orders 19, 20 and 21 a one-rare board has at most ten distances by the pair budget. At order 22 the only additional possibility has eleven lengths, with one pair at the diameter and 23 pairs at every other length; the [all-order unique-diameter theorem](https://github.com/plasma-ai/erdos/blob/5c555a89c6305fa110d3280c5e3561bfaff946da/wiki/research/erdos_132/unique_diameter_obstruction.md) rules it out. Two lattice templates do contain singleton distances within the twelve-site core, so an endpoint deletion is not assumed to preserve that core.

Run `node quadratic-observers.js 9` and `node polygon-observers.mjs 9` here, replacing 9 with 10 for the larger search. The exact outputs are results-9.json and results-10.json. The transfer from arbitrary planar sets to the fifteen classified templates relies on the published classification. No whole-chain Lean receipt is claimed.
