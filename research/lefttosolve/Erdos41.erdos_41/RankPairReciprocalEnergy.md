# An uncapped critical reciprocal energy for all rank pairs

For an n-site increasing integer B₃ row define d_ij=a_j−a_i and w_ij=2(j−i)−1 for i<j. There is no restriction on the physical diameter. For integers 1≤L≤H,

    Σ_(i<j, d_ij≤H) w_ij/max(L,d_ij)
          ≤ 3 (1 + Σ_(k=L+1)^H 1/k).                      (1)

In particular, writing S=n(n−1)(2n−1)/6, the complete all-pairs sum is ≤3(1+log⁺(S/3)) (and is zero for n≤1). The same finite inequality controls distributions of normalized rank displacements. If r is sampled with dr/r on [U,V], log(V/U)→∞, t independently uniformly on (0,1), and

    G(r,t)=(a_floor(r)−a_floor(tr))/r³,

then every joint moving limit (with +∞ allowed) satisfies

    ∫₀¹ (1−t) E[G(r,t)^(−1) |t] dt ≤ 9/2.                (2)

Zero increments have infinite cost and infinite increments have cost zero. These bounds hold for arbitrary changing finite rows as long as the largest rank is available. They strengthen the class of test functions in the [uncapped inverse-square-root energy](UncappedTiledRankIncrement.md).

**Finite proof.** The threshold mass A(x)=Σ_(d_ij≤x) w_ij equals Σ_i r_i(x)², where r_i(x) counts later points at distance ≤x. Indeed for each starting site the odd weights up to 2r_i−1 sum to r_i². The [two-orientation signed allocation](GlobalShortRankSpanAllocation.md) gives A(x)≤3x, while A(x)≤S from unrestricted ranks. Summation by parts at integral heights gives exactly

    Σ_(d_ij≤H) w_ij/max(L,d_ij)
       = A(H)/H + Σ_(k=L)^(H−1) A(k)/(k(k+1)),

which yields (1). For real 0<L≤H the matching bound is 3(1+log(H/L)). To remove any dependence on diameter, integrate A(x)/x² from x=1 to infinity. Splitting at max(1,S/3) and using A(x)≤min(3x,S) gives the stated complete bound.

**Moving-rank transfer.** First take η≤t≤1−η, and clip G^(−1) at 1/δ. To use a continuous compact test in the G variable, multiply by a continuous cutoff that is one up to K and zero from 2K onwards. For real ranks R≤r≤V put u=tr. Including dr/r and dt=du/r, the unclipped integrand equals

    (r−u) dr du / (a_floor(r)−a_floor(u)).

After clipping its denominator is at least δR³. Every contributing pair has physical gap at most 2KV³. On the rectangle r∈[j,j+1),u∈[i,i+1), the numerator is ≤j−i+1. In the trimmed range j−i≥ηR−2, so this is ≤(1+O(1/(ηR))) w_ij/2. Each rectangle has area at most one. Thus the clipped integral is at most (1+O(1/(ηR))) times 3/2 times

    1+log(2K/δ)+3log(V/R).

If U remains small, discard a bounded initial log segment and put R=max(U,R₀), then send R₀ to infinity after taking the moving limit. Before removing the cutoffs the discarded contribution vanishes as the logarithmic width grows. Weak convergence of clipped, compactly supported tests follows by compactifying G at infinity. Send K to infinity, δ to zero, and η to zero by monotone approximation. This proves (2).

**Consequences.** In every such limiting law, for Lebesgue-almost every t<1 the reciprocal normalized rank span has finite expectation. Jointly with the tiled Jensen inequality, (2) implies for any fixed 0<t₀<1 and c>0 that the upper moving frequency of a_floor(r)−a_floor(t₀r)≤cr³ is at most

    (9c/2) / ∫_(t₀)^1 (1−t)(1−t^(3L(t)))/(1−t³) dt,

where L(t)=floor(log(t₀)/log(t)). Sample the scaled ranks t^j r with probabilities proportional to t^(3j), as in [TiledRankIncrementCost.md](TiledRankIncrementCost.md), and apply conditional Jensen to x↦1/x inside the short outer event. The elementary interval-allocation bound, rather than this reciprocal test, gives a smaller constant in some small-width regimes.

The [exact native audit](verify_rank_pair_reciprocal.js) checks the odd-weight identity at 547,160 thresholds and all 11,216,780 choices of row and nonempty integral height interval in every zero-anchored B₃ subset of [0,40]. The [receipt](receipts/rank-pair-reciprocal.json) records the shared integer denominator. The proof of the moving limit is mathematical and the audit covers its finite inputs.
