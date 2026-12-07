# A degree-free neighborhood of the full regular sixteen-site Vega weighting

In the physical order 0 through 15, let u be the vector (1,3,3,3,3,1,3,3,7,7,6,7,7,6,1,1)/62 on the original index-three Vega graph. Every nonnegative normalized w with L1 distance at most **344/5425** from u admits a physical half s of unordered energy at most **1/50**. In the closed ball of radius **1/16**, the uniform stronger bound is **157248/7872512 < 1/50**. Some of these weightings have minimum weighted degree below 1/3, and zero coordinates are allowed.

The original adjacency is `physicalAdj()` in `../capacity-price-cones/generate-price-forest.mjs`, immutable producer 45510bb21977e73aa4b4d23fec9efdfa7941b35f. The center has weighted degree 21/62 on all sixteen sites. The complete true minimizing faces at the center, including original weighted minimum 35/1922, are recorded at e6492e22f32dd6b84e77d84fe0eb7c8ab406511c in `../minimum-degree/finite-razborov/Regular-original-Vega-three.md`.

## A finite cover for the truncated transport ball

Work first in unnormalized units in which the center vector c has mass 62. The radius for transferred mass is r, hence the normalized L1 radius is 2r/62. Fix disjoint sets D and J of sites losing and gaining mass. A capacity vector in this sign chamber has losses x_i satisfying 0 ≤ x_i ≤ c_i and sum(x) ≤ r on D. The gain vector y ≥ 0 on J has sum(y) = sum(x). The zero-loss case gives c. For positive loss, fix the distribution y_j/sum(x) among receivers. Its product with any convex decomposition of x into vertices of the truncated box gives a convex combination of capacity vectors with a *single receiver*. For a given loss vector x' in this decomposition, its entire sum goes to that receiver. This reproduces both x and y, since each x' enters with its convex coefficient and the receiver proportions sum to one.

At a vertex of the truncated box either all loss coordinates are at individual bounds, or the total is r and at most one loss coordinate lies strictly inside its interval. Indeed, a slack total with an interior coordinate admits a two-sided coordinate perturbation. A tight total with two interior coordinates admits a two-sided opposite perturbation. Thus the finite cover follows by enumerating saturated donors and at most one additional partly depleted donor, with each possible receiver.

Both numerical radii use 1<r<2. Four sites have capacity one and every other site has capacity at least three. Consequently the cover is c, 60 complete single-site transfers, 180 radius-r transfers from one large donor, and 840 transfers comprising one fully depleted singleton and one more donor. These are 1,081 distinct physical capacities. Their convex hull covers the whole real ball.

## Fitting physical halves and interpolating

Start from the four center half selectors encoded by (full-site mask, partial site, occupancy) = (3384,13,4), (5639,13,4), (10552,10,4), (12807,10,4). Every full site carries its entire integer center capacity. Each selector has mass 31 and unordered energy 70 in the center units. For each cover capacity and each selector, clip coordinatewise to the new capacities, then fill the missing mass at an available site with smallest current neighbor sum. Ties use the smallest physical index. Recompute prices each time a site becomes full. The choice is an explicit means of producing physical candidates. All mass, box and quadratic conclusions are checked directly on the produced selectors.

Let q_a denote a cover capacity and h_ka its fitted half for selector k. Given w = sum_a lambda_a q_a, set h_k(w) = sum_a lambda_a h_ka. Each of the four h_k(w) is a physical half for w. With A the physical adjacency matrix and unordered cost h^T A h/2, the mean of the four costs equals

    (1/8) sum_{a,b} lambda_a lambda_b sum_k h_ka^T A h_kb.

Every coefficient is checked using integers. With r=t/p, use capacities p*c, total 62p and half mass 31p. The checker divides the displayed coefficient by (62p)^2 when reading normalized energy.

| Transfer radius in center units | Real normalized L1 radius | Distinct capacities | Fitted halves | Distinct symmetric coefficient tests | Maximum sum of four ordered terms |
|---|---|---:|---:|---:|---:|
| 344/175 | 344/5425 | 1081 | 4324 | 584821 | 18835600 |
| 31/16 | 1/16 | 1081 | 4324 | 584821 | 157248 |

At 344/175 the maximum divided by 8(62·175)^2 is exactly 1/50; 7,750 coefficient entries attain that bound, of which 124 are diagonal. At 31/16 every individual averaged mixed coefficient bound is strict. Since the lambda_a lambda_b sum to one, at least one physical fitted half has energy no greater than the stated maximum. The proof imposes only nonnegativity, normalization and the stated distance.

For a concrete low-degree weighting in the smaller ball, transfer 3/2 center units from site 3 to site 0. Site 6 is adjacent to 3 and not to 0 in this physical order, so its neighbor sum becomes (21−3/2)/62 < 1/3. The L1 distance is 3/62 < 1/16.

Run `node verify-regular-sixteen-ball.mjs`. The output is `regular-sixteen-ball-replay.json`.
