# The radius 1/25 at every balanced pentagon vertex

Let c be any of the 102 sharp vertices of the closed heavy-core Vega16 capacity polytope P. For every v in P and every 0 ≤ t ≤ 1/25, the weighting (1−t)c+tv has a feasible half and complementary half with combined ordered energy at most 2/25. This enlarges the 3/1283 radius in the [directional argument](../capacity-polytope/DIRECTIONS.md).

For each of the ten balanced class splits of c, assign a half to every target vertex. At a flat target lift the same split through the stored common five-cycle coloring. At a strict target greedily minimize the mixed cost against the chosen reference half. Ties are settled by vertex index, so the selected policy at a vertex is fixed for every inner product in this calculation.

Write U=2/25, C_i for the mean mixed energy from c to target i and T_ij for the mean terminal mixed energy between targets i and j, using those correlated choices of halves. The exact first-order computation gives δ_i=U−C_i ≥ 0. At parameter r the mixed coefficient between endpoints i and j is

    (1−r)² U + r(1−r)(C_i+C_j) + r² T_ij.

The condition for this to be at most U is r(T_ij−U) ≤ (1−r)(δ_i+δ_j). Since both deficits are nonnegative, validity at r also implies validity at all t between 0 and r. The inner product is symmetric, so one comparison per unordered pair suffices. A convex combination of the target policies preserves feasibility. Expanding both energy factors and using the same coefficients for all ten policies proves the result for arbitrary v. At least one of the ten policies has cost at or below their mean. Choosing its less costly side and rounding to an extreme half gives the sparse mask required on this region.

There are 193,818,516 pairs per center and 19,769,488,632 center–pair checks in total. For both target halves together, T_ij ≤ 2/5 follows from the whole-capacity product and the independent-neighborhood bounds. Ordering by deficit allows one comparison to discharge a whole suffix. The remaining 104,742,044 products were evaluated explicitly with exact integers. All 102 centers passed at 40/1000. The remaining 19,664,746,588 products are covered by the uniform 2/5 bound. The receipt contains the per-center counts and the script verifies the input hashes, class colorings, neighborhood bounds and exact target assignments.

Run `node verify_sharp_pairs.mjs` in this directory to replay the calculation. The original polytope enumeration and its independent native replay are in the sibling capacity-polytope directory.
