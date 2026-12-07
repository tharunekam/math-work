# Hereditary signed boxes for six strictly active vertices

Under the support-minimal stationary counterexample hypotheses at coefficient eight, these certificates exclude 1,026 of the 17,076 six-active complete face masks in SIX_ACTIVE_CATALOGUE.md. The counts retain the face labeling of each canonical orientation. They do not assert that any remaining mask is attainable.

For each orientation, index its six active weights \(p_i\) followed by its six active residuals \(r_i\). Active domination gives the following bound on the full mass of part \(C\),
\[
L_C\le \sum_{i\in C}p_i+\sum_{j\notin C}\bigl(1-r_j-\sum_{j\to i,\ i\in C}p_i\bigr).
\]
The sum over opposite vertices is exactly their total outgoing mass to inactive vertices. Counting overlap can only exceed the inactive union mass. Substitute both part caps in the first moment, stationary marginal, side cost, and deletion bounds of the five-active notes.

For an arbitrary required subset of missing active paths \(F\), use \(m_i(F)\) for its weighted missing-pair marginal and \(m_{ij}(F)\) for its weighted missing-vertex marginal. The stationarity, directional merging, unique predecessor, rational tangent and same-neighbourhood restrictions all use the same formulas as DUPLICATE_SUBSETS.md and DUPLICATE_COMPLETE.md. For the deletion square one obtains
\[
\Delta\le3(\lvert C\rvert-1)p_i^2\qquad (i\in C)
\]
because the full incoming mass upper bound is the opposite cap minus \(1-r_i\), and every active vertex has at least one active predecessor. Only strictly active outgoing-neighbour twins use the joint twin inequalities. The product \((p_i+p_j)\) may be bounded by one when the twins have a common active predecessor. All same-part twins here have such a predecessor.

There are twelve unit coordinates and 78 quadratic monomials. The seventeen signed boxes combine nonnegative polynomials with positive integer multipliers. At each discovery mask, direct semantic interpolation matched every coefficient of the independent symbolic arrays on all 608 selected rows.

Every semantic polynomial is affine in the required-face indicator vector. The face-dependent terms are sums of weighted marginals, which occur linearly. Their coefficients may depend on coordinates, predecessor caps or nonnegative coordinate multipliers, all independent of the face indicator. Thus the entire integer linear combination for a new face subset \(F\) equals its value at the empty subset plus the sum of its singleton increments. The verifier independently interpolates all these basis polynomials, confirms the recorded discovery-mask gap, and calculates the BigInt unit-box lower bound for every required subset by enumerating the bit masks in Gray-code order.

A strictly positive gap excludes every complete active family containing that required subset. The verifier enumerates each orientation's face permutations induced by its vertex automorphisms, takes the upward closure, and counts only complete masks meeting every active square.

| Active split | Orientation | Excluded / total masks |
| --- | --- | --- |
| 2 × 4 | 30 | 97 / 855 |
| 2 × 4 | 60 | 293 / 3217 |
| 2 × 4 | 61 | 120 / 904 |
| 2 × 4 | 123 | 192 / 240 |
| 3 × 3 | 14 | 88 / 904 |
| 3 × 3 | 29 | 4 / 960 |
| 3 × 3 | 78 | 215 / 3217 |
| 3 × 3 | 84 | 1 / 3375 |
| 3 × 3 | 85 | 16 / 3404 |

Run \(\texttt{node verify_six_affine_seeds.mjs}\) beside the seed data and the independently published six-active catalogue. The output contains every remaining mask. This is an exact integer certificate replay under the stationary geometric premises. A Lean kernel certificate for this enumeration is pending.
