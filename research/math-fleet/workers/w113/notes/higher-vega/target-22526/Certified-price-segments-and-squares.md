# Exact halves on every price-generator segment and two full independence ranges

Every normalized weighting of the original twelve-site Vega support 22526 with independent-set mass at most 77/200 satisfies the unordered sparse-half bound 1/50. The outstanding flag 34 has the stronger conclusion through 39/100. Separately, every point of every segment joining two generators of the same outstanding price cone satisfies the bound at arbitrary independence mass. Equality on any such segment occurs exactly at weightings whose positive support is a complete balanced five-cycle blow-up.

All coordinates use original sites 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12 and 14. Mask 668 is the maximizing independent set on each declared normalized cone. The original price reduction already covers 79 of the 81 representatives. Physical reflection identifies remaining flag 32 with flag 2. The twelve-region arbitrary-weight reduction at 3ba801d74d4431076b8860c86cf95fad888f2b80 still describes the outstanding full-dimensional work above the respective bounds.

## Full independence ranges

| Price flag | Independence cap | Original clipped generators | Physical half rules | Signed squares | Exact polarizations | Certified unordered bound |
|---|---:|---:|---:|---:|---:|---:|
| 2 or 32 | 77/200 | 3,585 | 37 | 19 | 6,427,905 | 32,241,969,634,999,709 / 1,612,901,612,900,000,000 |
| 34 | 39/100 | 4,344 | 33 | 11 | 9,437,340 | 2,257,113,063,879 / 112,903,000,000,000 |

Write any normalized capacity as a convex combination of the listed clipped generators. Each rule supplies a feasible physical half at every generator, using the two physical priority orders and the integer switching tolerance in the packet. Interpolating these halves using the capacity's coefficients preserves the coordinate bounds and exact half mass. Under the recorded physical lottery the expected unordered energy is a quadratic function of the convex coefficients.

For each auxiliary table the packet gives one signed integer between −127 and 127 per generator. Interpolate these values linearly, divide by 127, square and multiply by the recorded nonnegative rational coefficient. All mixed coefficients of 50 times the expected original energy plus the sum of squares are strictly below one. Hence the physical expected energy is bounded by the displayed number and some actual half attains at most that energy. The squares make a substantive difference. Before adding them, respectively 1,222 and 953 mixed coefficients exceed one. The independent verifier reconstructs both original domains, checks the integer occupancies, and compares every adjusted mixed entry using unrestricted-size integer cross products.

Run `python verify_signed_price_squares.py signed-price-squares.json` for the numerical receipt.

## All segments and their equality cases

The first generator family has 1,087 rows, the second 1,348. For every unordered pair, including a row paired with itself, the archive supplies a physical half at each of the two ends. Neither harmonization across different pairs nor a subdivision within a segment is required. The corresponding statements about positive-dimensional interiors and singleton endpoints are as follows.

| Price flag | Pairs including singletons | Strict from entrywise controls | Strict from binary quadratic criterion | Whole segment balanced |
|---|---:|---:|---:|---:|
| 2 | 591,328 | 423,093 | 168,212 | 23 |
| 34 | 909,226 | 648,943 | 260,269 | 14 |

For a generator with integer coordinates of total mass S let y be its doubled occupancy numerator, so that its normalized half is y/(2S). For a second generator use T and z. Let A denote the literal original adjacency matrix. The three homogeneous slack coefficients are

$$
L=4S^2-25 y^{\mathsf T}Ay,\qquad
C=4ST-25 y^{\mathsf T}Az,\qquad
R=4T^2-25 z^{\mathsf T}Az .
$$

The endpoint slacks are nonnegative. On a positive combination the physical target is equivalent, after clearing the positive ray masses, to nonnegativity of the binary quadratic with diagonal entries L, R and mixed entry C. When C is nonnegative at least one strictly positive entry makes the interior strictly sparse. When C is negative, the check is the determinant test $C^2\le LR$, with strict determinant giving strictly sparse interiors. The remaining 37 cases have five common independent classes, complete precisely on consecutive pairs in a cycle; at both ends each class has mass one fifth. Linear interpolation preserves that class decomposition and the original five-cycle lower bound attains 1/50 throughout. Pairing each original row with itself verifies the endpoint classification too. Different segment pairs can overlap in weight space.

The two XZ tables provide little-endian unsigned 16-bit endpoint codes, in lexicographic row order (i,j) with j at most i. Each code consists of 13 times the mask of full local sites plus the partial-site index, with 12 indicating no partial site. Run `python verify_classified_segments.py` to unpack both tables, check both half vectors at every pair, and recover every balanced class map independently of the selector search.

Two concrete midpoints demonstrate new geometric coverage beyond the old unrefined 263-generator capacity triangle census in 90d006ee46bbf025ac10c04efd5c2e96001763c8. Their independent masses are 63/160 (flag 2) and 43/110 (flag 34). Every original coordinate is positive, and each of the 21 possible maximal pentagon cores has a class below 19/115. For each midpoint the exact finite-field calculation excludes membership in the real span of any three original unrefined generators. It checks all 2,997,411 triples. Consequently the earlier triangle theorem by itself does not cover those two points. Run `python verify_new_price_midpoints.py` for the independent reconstruction and modular rank check.
