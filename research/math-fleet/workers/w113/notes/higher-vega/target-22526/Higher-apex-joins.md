# Strict sparse halves on two enlarged original twelve-site polytopes

Consider every real probability weighting on the literal mask 22526 for which the normalized capacities belong to either convex hull below. All weights in both hulls have unordered minimum half energy strictly below 1/50.

| Original owner-668 region | Whole lower polytope | Lower primitive generators | Higher original apexes joined simultaneously | Higher apexes at independence mass 2/5 |
|---|---|---:|---:|---:|
| U2 | independence mass at most 77/200 | 3,585 | 135 | 59 |
| U34 | independence mass at most 39/100 | 4,344 | 347 | 311 |

The twelve occupied physical labels are 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12 and 14. The zero-based indices in `higher-apex-joins.json` bind the higher generators to the original ordered `sharp-joins` files. U2 and U34 require their respective original owner and price-region conditions. These full-dimensional regions include weightings on both sides of the previously certified independence caps.

## Proof

At a primitive capacity v of mass S, a doubled physical half y satisfies 0 ≤ y ≤ 2v and sum y = S. Its normalized half is y/(2S). With A the original symmetric edge-incidence matrix, its unordered energy is yᵀAy/(8S²). In units of the target 1/50 the normalized mixed cost with another half z at mass T is 25 yᵀAz/(4ST).

First draw the common original price rule k. At each higher apex choose its prescribed actual half conditional on k. At the 53 higher apexes with a supplementary distribution, draw independently of the other apexes given k. At each lower generator take its original price half. Convex interpolation always gives a physical half at the interpolated capacity. For distinct apexes the expected mixed edge cost conditional on k is the original bilinear form of the two conditional mean selections. The higher self-cost is the mean of the individual quadratic costs. At least one outcome achieves at most the expected energy.

Subtract the original nonnegative signed squares from the normalized quadratic slack, extending the square values by zero at each added apex. The previous signed certificate gives positive lower-lower coefficients and the new calculation verifies every one of the 1,991,343 lower-higher coefficients. All 482 higher self-coefficients are positive. Write Q for the remaining higher block and bᵢⱼ=max(0,−Qᵢⱼ) for each distinct pair. The supplied integers zᵢ in {1,2,3,4} satisfy the exact row inequalities rᵢ = Qᵢᵢ − Σⱼ≠ᵢ bᵢⱼ zⱼ/zᵢ > 0. For every nonnegative real coefficient vector x, the quadratic is bounded below by Σᵢrᵢxᵢ² plus the sum over pairs of bᵢⱼ times (√(zⱼ/zᵢ)xᵢ−√(zᵢ/zⱼ)xⱼ)². This proves strict positivity across the entire two hulls, including all boundary combinations. The exact U2 and U34 comparison matrices absorb 62 and 61 nonpositive off-diagonal pairs, respectively.

Run `node verify_higher_apex_joins.mjs`. The original lower-square proof is independently reproducible by `python3 verify_signed_price_squares.py signed-price-squares.json`. The new verifier reconstructs the exact clipped generators and binds their hash, the original price lottery, the physical adjacency, and every signed field before reconstructing all endpoint and mixed controls with integer arithmetic. A later packet can pass a different filename to the same verifier, with rational signed-square values at higher generators represented in thousandths of the original field units. [Original signed-square certificate](https://github.com/tharunekam/math-work/commit/563f9ef25b6b3b2440f8068a8905ad0a952ad117)
