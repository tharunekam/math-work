# Two independent additional squares above every circular fourteen-site model

For m=13,14,15 scale a regular m-gon to circumradius one. Use its squared chord levels 2−2cos(2πj/m) for 1≤j≤floor(m/2), adding the squared radius 1 exactly for m=13. Call the seven resulting squares H. For any distinct positive x,y outside H, at least one of the first five chord lengths has no possible three-neighbor pin in the full palette H∪{x,y}. Each of the first five chords is strictly shorter than the maximal chord, so its edge count is at most the number of sites in every planar set with distances from the palette. The same hue works for an arbitrary family of independent sets using the common palette.

The nonlattice fourteen-point seven-distance configurations are R13 with its center, R14, and R15 minus a vertex. Each of these realizes its seven-square palette. Together with the triangular model certificate in the adjacent TWO-INDEPENDENT-SQUARES-TRIANGULAR-CORE.md, this covers every nine-distance configuration containing a fourteen-point seven-distance subset, using the published fourteen-site catalogue for this final implication. The corresponding statements conditional only on the explicit palettes are independent of the classification.

## Necessary polynomials

For each candidate circumradius R and three candidate squared lengths a,b,c, the pin equation is R[4ab−(a+b−c)²]−abc=0. Reduction at the prime below checks that old levels alone cannot satisfy this equation for any of the first five radii. Requiring a new unknown therefore gives the same 81 primitive possibilities before deduplication as in the triangular argument: 36 univariate equations for x, their 36 partners for y, two mixed equations with no old level and seven mixed equations with one old level.

Write T=2cos(2π/m). Work exactly over the ring A=Z[T] with T reduced modulo its monic real cyclotomic minimal polynomial. In ascending coefficient order the polynomials for m=13,14,15 are respectively (−1,3,6,−4,−5,1,1), (1,−2,−1,1) and (1,4,−4,−1,1). The recurrence s₀=2, s₁=T and sⱼ₊₁=T sⱼ−sⱼ₋₁ gives the squares 2−sⱼ. All operations on A use signed integers with exact monic polynomial reduction.

## Exact saturation before specialization

Assume all five designated radii admit pins in the true palette. Choose one pin curve F from chord step one and one curve G from step two. For each of these 81² choices the program computes one projected eliminant in each coordinate over A. The quadratic Sylvester expression and its linear specialization are as in the triangular proof. If both input equations are independent of one coordinate, either univariate equation yields a necessary polynomial in the other coordinate. The opposite projection checks their constant resultant. Every computed polynomial is nonzero.

In each projection remove every factor z−a for a∈{0}∪H by exact synthetic division over A. These factors cannot vanish at a true new positive square. The modular precheck inside the division loop only avoids a redundant exact remainder evaluation when the value is visibly nonzero. Every actual division requires all coefficients of the exact remainder in A to vanish.

At p=8191 specialize T to 192, 2145 or 2094 for m=13,14 or 15 respectively. The script checks the minimal polynomial, the primality of p, the distinctness of palette residues and the absence of old triangles at each designated radius. For each of the two post-saturation coordinate polynomials in every system it verifies the characteristic-zero leading coefficient remains nonzero modulo this prime. Thus both true coordinates are integral over the local ring A localized at the indicated maximal ideal: divide the polynomial by its unit leading coefficient to obtain a monic relation. This check covers all 39,366 projected polynomials. If one is a nonzero constant the system is already impossible.

For the remaining systems A localized at this ideal, adjoined with both true unknowns, is an integral extension. Lying-over supplies a maximal ideal above the specified prime. The two reduced unknowns then lie in a common algebraic extension of the finite residue field and satisfy every selected pin equation. This establishes the direction of specialization required to exclude complex or real roots. In particular, possible nonintegral unknowns and roots congruent to an old level are both handled by the preceding exact tests.

## Modular elimination

Keep a univariate polynomial V for each possible projected coordinate. To impose one additional radius, take a fixed earlier curve F and each possible extra curve J at that radius. Its Sylvester eliminant in the other coordinate supplies a necessary polynomial E. If both curves are univariate in the retained coordinate, use their polynomial gcd. A zero resultant imposes no constraint. Otherwise intersect E with the candidate polynomial by taking gcd(V,E). Take the lcm of these gcds over all 81 allowable J, and apply the same operation using the second earlier curve G. The corresponding cuts after each new radius may retain extraneous coordinates because they allow different J or different partners in the other coordinate. They always contain both projections of every genuine solution. A constant candidate polynomial in either coordinate excludes the system.

| Model | Initial systems | Excluded by initial projections | After first two radii | After third | After fourth | After fifth |
|---|---:|---:|---:|---:|---:|---:|
| R13 with center | 6,561 | 2,601 | 3,960 | 4 | 0 | 0 |
| R14 | 6,561 | 2,601 | 3,960 | 98 | 0 | 0 |
| R15 minus one vertex | 6,561 | 2,601 | 3,960 | 99 | 4 | 0 |

At least one designated nonmaximal hue consequently forbids every three-spoke pin over the real plane. Its degree at each site is at most two, and the unordered-pair bound follows.

Replay with `node two-independent-squares-circular-cores.mjs`. The adjacent JSON records the exact V8 execution output. The proof concerns these specified metric families. Its native Lean assembly and the general Erdős 132 theorem remain open.
