# Exact physical half portfolios on the remaining original price faces

On an integral capacity ray of mass S, enumerate all twelve choices for the partially filled site and all subsets of the other eleven sites. An endpoint of the half box is encoded by thirteen times the subset mask plus the partial site. The stored selected masses are doubled integers with sum S. Each pair of original rays i,j is tested with the literal physical adjacency matrix B. For positive integral portfolio weights h,

    25 Σₕ h yₕᵢᵀ B yₕⱼ ≤ 4 Sᵢ Sⱼ Σₕ h

is exactly the cutoff of 1/50 for the unordered energy. A convex combination of ray capacities admits the corresponding interpolated half for each portfolio term. The sum of its weighted energies obeys the cutoff by polarization, and at least one half has energy at most the cutoff.

The discovery script prices discrete endpoint choices directly using the current dual weights on ray pairs. Each coordinate step enumerates every retained original box endpoint at that ray. The certificate consists of the final integral portfolios. The check reconstructs the original cut cones, all half boxes, the signed or pulled subdivisions, and the physical half energies independently of the discovery LP.

| Original flag and relative path | Previously closed/open | Closed/open after replay | Mixed inequalities across the original parent |
| --- | --- | --- | --- |
| 34, 53/54 | 330 / 47 | 358 / 19 | 1,380,276 |
| 2, 44/6 | 45 / 22 | 46 / 21 | 243,981 |
| 2, 45/54 | 37 / 16 | 38 / 15 | 240,774 |
| 2, 56/6 | 24 / 19 | 27 / 16 | 252,663 |

The first row includes transport across the authenticated physical automorphism between child branches 46 and 48. Run the standalone source checker with one original region per process, for example `node replay-priced-frontier.mjs 34-53-54`. Its manifest binds the compressed bytes, recovered JSON, reconstructed ray pair counts and remaining frontier. The numerical proof for each resulting leaf is exact. Each open count denotes unresolved pull regions in the identified original parent.
