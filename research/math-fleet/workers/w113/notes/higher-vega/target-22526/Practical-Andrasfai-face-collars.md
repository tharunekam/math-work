# Explicit stability under arbitrary outside mass at Andrásfai faces

In the full original Vega16 graph, suppose a normalized weighting has total mass at most **3/204,800,000** outside any one of the ten registered fourteen-site domains mapping to the eleven-vertex Andrásfai graph. Then its minimum unordered half energy is at most **1/50**. Equality holds exactly when its occupied physical graph is a complete balanced five-cycle blow-up. The conclusion allows positive weights on all sixteen vertices. The ten domains contain 54,784 faces, with repetitions removed.

On either twelve-site target there are two particularly relevant deletions. For mask 22526 delete site 8 or 10. For mask 24542 delete site 10 or 14. The same bound and physical equality classification follow whenever the total weight outside any one of those eleven-site domains is at most **1/38,400,000**. This applies even if some of that mass falls on vertices outside the twelve-site target.

Here is the general finite-graph argument. All graphs below are triangle-free and the outside weights can lie on arbitrarily many sites. Let W be a set admitting a given homomorphism to A₂, A₃ or A₄; A₂ is the five-cycle. Use the standard fold of A_d minus one colour to A_(d−1). Assume K≥1 bounds the number of original sites in any single five-cycle fibre after every possible sequence of folds from the given map. A bound on the cardinality of an independent set of W always suffices. Set

$$
\sigma=3/(100K),\qquad R_2=3\sigma^2/40,\qquad R_3=R_2/24,\qquad R_4=R_2/288.
$$

For each d in {2,3,4}, total original mass at most R_d outside W guarantees the asserted physical inequality and equality classification.

## Putting an inside half back in the full graph

Write the full weighting as (1−t)z+tv, where z and v are its normalized inside and outside restrictions. From any inside half s of unordered cost B, form the full half (1−t)s+tv/2. Its cost is at most

$$
(1-t)^2B+t(1-t)/4+t^2/16.
$$

The cross term uses the inside selector mass 1/2. The outside term follows from weighted Mantel: moving all weight of either of two nonadjacent occupied vertices to the other makes the edge mass no smaller in one of the two directions; repeat until the support is a clique. This gives at most 1/4 before halving. Thus, in particular, the full cost is strictly below B+t/4 for t>0.

## The five-cycle base

Let c_i be the five masses of z on the colour classes, with cyclic indices. If some class is empty their values still sum to one. Put T=max_i(c_i+c_(i+2))−2/5≥0. These nonconsecutive pairs of classes are independent in the physical graph. Write u_i=c_i−1/5 and e_i=u_i+u_(i+2). Then ∑e_i=0, e_i≤T and u_i=−e_(i+1)−e_(i+2). Thus −2T≤u_i≤3T for every i.

If T≥σ²/8, the inside has an independent set of mass at least 2/5+T. For 2/5+T≥1/2 it has an independent half. Otherwise Razborov's independent-set inequality bounds its unordered minimum by 1/50−3T/20−T²/2, or gives zero if the actual independent mass is at least 1/2. The right side is decreasing over the whole applicable range. The result for rational weights follows by independent blow-up and extends to real weights by continuity. In particular the strict inside margin is at least 3σ²/160 = R₂/4. Adding outside mass t≤R₂ retains strict sparsity, including the outer endpoint. [Razborov, Theorem 3.6, with the probability normalization in the Andrásfai proof](https://github.com/tharunekam/math-work/commit/49ef5bba309c8787d8b4f46188bda5060ab80502)

Now suppose T≤σ²/8. All five classes have positive mass. Inside each colour retain just the individual sites of z-mass at least σ. The original, unnormalized retained class mass is at least

$$
 (1-R_2)(1/5-2T-K\sigma)>1/6>19/115.
$$

If all five pairs of consecutive retained classes are completely joined, the thick-core theorem already gives the full result, with arbitrary outside weights and its precise physical equality condition. [Thick-core theorem](https://github.com/tharunekam/math-work/commit/ab193554dc168e53c14ac59281f02310ee8cff73)

Otherwise take a missing actual edge between retained x and y in consecutive classes i,i+1. Normalize each of z's colour classes to exactly one fifth, keeping each conditional distribution, obtaining z'. Both chosen sites have z' mass at least σ/(1+15T)>99σ/100. Select all of classes i and i+3, and one half of class i+1 in every fibre. This is a half for z' and its physical cost is at most 1/50−(99σ/100)²/2. Only the i to i+1 class pair could contribute, and the x,y contribution is missing.

The total variation distance from z' to z is half of ∑|u_i|, at most 15T/2. Clipping the half vector to z and filling the missing mass h costs at most h(1/2−h)+h²/2≤h/2. Here h is at most the total variation distance, so the adjustment costs at most 15T/4≤15σ²/32. The resulting inside margin exceeds R₂/4 since (99/100)²/2−15/32>3/160. This again gives a strictly sparse full half. The complete balanced physical five-cycle attains 1/50 by its five-class endpoint minimization. [Circular rigidity and balanced physical equality](https://github.com/tharunekam/math-work/commit/49ef5bba309c8787d8b4f46188bda5060ab80502)

## Deleting a light colour or using the positive-colour margin

Proceed from d−1 to d for d=3,4. On W, let δ be the smallest normalized colour mass in the given A_d map, and put r=R_d, r'=R_(d−1). If δ≤r'−r, omit that colour and fold the remaining colours to A_(d−1). At most t+(1−t)δ≤r' original mass is now outside the smaller domain. Its possible final cyclic fibres obey the same K bound. The previous case gives exactly the required assertion for the full weighting.

If δ>r'−r, apply the full-colour Andrásfai inequality on the pushforward of z, then select the same fraction in every original fibre to pull the half back. The unordered inside cost is at most (2−βδ)²/200, with β=3(d−2)/5. Its gap below 1/50 is at least β(4−β/(3d−1))δ/200. For both d=3 and d=4 this constant times (r'−r) exceeds r/4. Adding the outside mass as above gives strictness. The fold and the arbitrary-weight inequality are proved at all indices in the original circular source. [Andrásfai inequality and exact colour fold](https://github.com/tharunekam/math-work/commit/49ef5bba309c8787d8b4f46188bda5060ab80502)

The replay verifies all 11·8 ordered pairs of colour deletions on each of ten original A₄ maps and four exceptional eleven-site maps. It confirms the maximum fibre sizes K=4 and K=3 respectively, including every mapped original edge at both intermediate stages. It also checks the estimates at the largest possible σ=3/100; the numerical inequalities only improve as σ decreases after common positive factors are divided out. Run `python verify_practical_andrasfai_collars.py` from the worker directory. Its original source hashes and exact rational radii are recorded in `practical-andrasfai-collars-replay.json`.
