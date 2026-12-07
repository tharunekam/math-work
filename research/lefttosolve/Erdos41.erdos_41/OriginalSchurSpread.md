# A sufficient occupancy condition for the original zero liminf

Let A be an ordinary B₃ set of natural numbers. At width T≥1 use the genuine positive cells [1,T],[T+1,2T],… . For each integer r≥1 let E_r(k) be the excess over r in the number of the first 2r cells with at least k sites, with truncation at zero. Define

    J_r(T,M) = Σ_{k=1}^M (k³−(k−1)³)(3E_r(k)²−E_r(k)).

For any finite family K with r<s implying 2r≤s, the sum of the J_r is at most 4(3T−2), by the signed cell budget and sharp upper-half Schur count. All cell positions and upper endpoints agree exactly with the original positive prefix. Specifically, translating A by T−1 puts the positive cells in homogeneous indices 1,…,2r; additive cancellation preserves the n-term multiset condition at every order. The translated physical cell counts add to |A∩[1,2rT]|.

Write B(N)=|A∩[1,N]|. Fix nonnegative integers p,C. The number of test radii satisfying both

    2rT ≤ p B(2rT)^3,     B(2rT)^3 ≤ C r J_r(T,M)

obeys 2T|K_good|≤4pC(3T−2). Indeed cancel r in the pair of inequalities and sum over the selected scales. In particular |K_good|<6pC whenever pC>0.

Suppose some fixed C permits arbitrarily many separated r in a single finite test (T,M may depend on the test) with B(2rT)^3≤Cr J_r(T,M). For any p and any initial horizon N₀ discard the at most N₀ smaller indices. With more than 6pC remaining tests one must have p B(2rT)^3<2rT beyond N₀. This is the natural-number witness for every cubic coefficient, hence the real liminf in Erdős 41 is zero.

One sufficient way to meet the test is for a fixed positive fraction δ of all prefix sites to lie even in the r least-occupied cells at arbitrarily many separated scales simultaneously. The order-statistic identity and weighted Hölder bound in ExactUpperHalfSchurCells give L_r³≤(2r/3)J_r once M reaches the maximum tested occupancy. Thus B³≤(2/(3δ³))rJ_r. The missing unconditional assertion is that some such spread, or a different source of unboundedly many tests, must occur in every cubic-density candidate. The separate near-model examples show why loss of mass in the least occupied cells is a substantive possibility.

The formal source OriginalSchurSpread states the exact finite product bound and the conditional real zero endpoint. Verification on a genuine pinned Lean runner remains pending. The native checker computes 98,304 independent threshold/cubic-coefficient ledgers in three true parents and evaluates the two defining inequalities without replacing prefix counts by an asymptotic surrogate.
