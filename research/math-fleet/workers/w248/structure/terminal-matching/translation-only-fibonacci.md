# One-step translation matchings with a uniform Fibonacci-defect bound

Write M_d for the largest matching between the actual signed spheres at d and d+1 using **only** edges x↔xT or xT⁻¹. Write g_d for the true sphere counts and b_d=g_d+g_(d−1)−g_(d+1). For every n>2 and d≥4,

    g_d−M_d ≤ b_d + 4    at even n,
    g_d−M_d ≤ b_d + 6    at odd n.

At every d≥B+3 the additive correction can be omitted, where B is the last positive central delay in the two-cutoff theorem. Thus all but at most g_(d−1)+6 upper points have distinct translation predecessors at every such transition (and g_(d−1) suffices beyond the cutoff). For n=2 the bounds are immediate from the exact finite sequence. The maximum matching actually satisfies the zero-correction inequality at every tested signed n=3,…,115 and d≥4. These inequalities differ from a full-radius inward matching and do not require monotonicity of the spheres.

For the projective group use h_d and b*_d=h_d+h_(d−1)−h_(d+1). In the rotation-first canonical shortlex tree every parent at depth d≥2 has at most one translation child; only translation-ending parents have a rotation child. Hence the canonical translation edges already form a matching with lower deficiency at most b*_d for d≥3: if U_d counts translation endings, the three nonnegative parts of b*_d are h_d−U_(d+1), U_d−(h_(d+1)−U_(d+1)), and h_(d−1)−U_d. The first term is exactly the deficiency of this partial matching.

Consider the inverse images of the two projective layers in the signed group before correcting their central heights. A projective translation matching lifts to two disjoint signed copies, by following its prescribed T or T⁻¹ edges from both lifts. The actual signed sphere of depth d deletes a_d points from the full double inverse image and admits e_d points delayed from earlier depths. Consequently the signed lower deficiency is at most 2b*_d+e_d+a_(d+1): deleting lower points cannot worsen lower-side deficiency, and only deletion of an upper point or admission of a lower point can worsen it by one. Since g_i=2h_i−a_i+e_i, subtraction gives

    (g_d−M_d)−b_d ≤ a_d+a_(d−1)−e_(d−1)+e_(d+1).

For 0≤k≤m=⌊n/2⌋ let w_k=2 except at 0 and the even antipode where w_k=1; elsewhere put w_k=0. Then a_i=w_i for i≤B and zero otherwise. Also e_i equals w_(i−2) for an originating exponent i−2 in [0,A], plus w_(i−1) if A<i−1≤B. In particular each a≤2. At d≥4 the value e_(d+1) is at most 2 except if d−1=A and d≤B at odd level, in which case it is 4 but e_(d−1)≥2 (the originating exponent d−3 lies between 1 and A). This proves the odd bound six. At even n there is no delay one, so e_(d+1)>0 implies d−1≤A and e_(d−1)=2, proving the even bound four. At d≥B+3 all three positive terms on the right vanish.

## Exact line-by-line verification

The translation cycles are indexed by primitive first columns. Outside the projective coset ⟨t⟩, both of its signed cycles have exactly the same height profile as the projective one. On the exceptional coset the heights are l_k=|t^k| and l_k+δ_k, cyclically indexed by k mod n. Thus the exact signed matching is twice its projective counterpart plus the matching count on l+δ minus that on l. This equality holds independently at each pair of depths.

For each cyclic sequence of heights mark an edge by its lower height d if its endpoints differ by one, and leave it unmarked if horizontal. A maximal consecutive run of edges with the same mark d is an alternating path on the two layers. An even-length run has one unmatched endpoint on the side to which both endpoints belong. An odd-length run pairs perfectly. Entire alternating cycles pair perfectly, and every isolated point contributes one on its own side. The checker uses this exact path decomposition for all depths in one pass per translation cycle, reconstructing both sides' deficiency independently and requiring the resulting matching sizes to agree. The CSV covers 2936 nonempty consecutive signed transitions. Among them every transition with d≥4 satisfies g_d−M_d≤b_d without an additive correction. Whether that sharper bound always holds is open here.
