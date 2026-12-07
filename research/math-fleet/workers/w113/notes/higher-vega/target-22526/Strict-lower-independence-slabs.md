# Strict sparse halves on two complete lower independence slabs

On the physical twelve-site support 22526 let α be the maximum weight of an independent set. On each of the two remaining 668-owner price cones it equals the weight of the registered set I={3,4,5,8,10}. All weights are real, nonnegative and sum to one. The original unordered minimum m obeys the following strict bounds throughout each full clipped polytope.

| Original price cone | Entire range covered | Upper bound for m | Clipped vertices |
| --- | --- | --- | ---: |
| 2 | 23/65 ≤ α ≤ 3/8 | 5314631/266667200 | 2,320 |
| 34 | 16/45 ≤ α ≤ 19/50 | 49780149/2500000000 | 2,912 |

Both fractions are below 1/50. The lower endpoints are the actual minima of α on their respective physical cones, each attained at a single original generator. Positive original site weights and prescribed support sizes are unnecessary for either conclusion.

For a capacity generator v of integral mass S and a fixed ordering of the twelve sites, greedily take doubled capacity from the sites in order until the total reaches S. Call the resulting integral vector y. Then y/(2S) is a feasible half for v/S. If w is an arbitrary convex combination of normalized generators, the same convex combination of their selected halves is a feasible half for w.

The packet records a rational lottery on physical orderings in each range. For each unordered pair of generators vᵢ,vⱼ the exact expected polarized numerator is the sum of h·yᵢᵀAdj yⱼ across the lottery's integer weights h. The denominator for unordered energy is 8·(Σh)·Sᵢ Sⱼ. The largest exact fraction attained across all pairs is displayed above. Nonnegative interpolation coefficients retain this bound on the mean energy, so at least one actually feasible half attains the bound or better.

The independent checker starts from all 1,087 and 1,348 complete original generator sets, reconstitutes the original supporting inequalities, and intersects their edges with the stated α cap. Its common-face incidences determine adjacency among rays. It includes every original vertex remaining below the cap and every actual crossing edge intersection. At 2,320 and 2,912 vertices the two exact checks cover all 2,692,360 and 4,241,328 unordered pairs including the diagonal. They complement the separate exact classification at α=2/5 and its uniform upper neighborhood. Weights in the remaining intermediate ranges still require further treatment.

Run `python verify_lower_independence_slabs.py` with NumPy installed. Native integer array operations run after explicit arbitrary-precision overflow bounds. The final rational comparisons use arbitrary-precision integers whenever necessary. The verifier records a digest of the independently generated sorted ray data. The baseline generator derivation can be replayed from `verify-sharp-hull-joins.mjs` at 5d0529081ab9045d0afb0752b439e18b57b8ca38.
