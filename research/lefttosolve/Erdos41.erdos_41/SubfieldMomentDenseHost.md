# A high-density threshold for positive peaks and a sharp host distinction for universal profiles

Fix h≥2 and γ=2/(h²+2). There are constants δ_h,c_h>0 such that whenever the complement of a host S⊂ℕ has upper natural density less than δ_h, every finite B_h prefix in S has an infinite globally maximal B_h extension A⊂S, avoiding any prescribed finite disjoint forbidden set, with

    A(X) ≫ X^γ,
    liminf log A(X)/log X = γ,
    limsup A(X)/X^{1/h} = c

for any specified 0<c≤c_h. No convergence to density one is needed for this result. In contrast, hosts of lower density arbitrarily close to one may prevent every subset from having a positive constant macroscopic density profile, independently of any additive restrictions.

## Keeping the lower front when missing sites have small positive density

Use the proof of [SubfieldMomentHost.md](SubfieldMomentHost.md). Choose stage primes as there and let G=(h+1)(h+2)(h²+1)h^{2h−3}. All constants controlling expected misses are uniform in the stages. More precisely, each subfield prefix of k sites has expected misses at most C_h ε_R k, and the first t exterior lines have expected misses at most C_h ε_R pt. The dyadic variance bounds remain unchanged for arbitrary hosts. Choose δ_h so small that both expectations are less than one eighth the corresponding population for large R; also take δ_h<1/16. Chebyshev and the dyadic union bound give a transformation keeping a fixed positive fraction throughout the subfield and exterior fronts and at least half the full outer population. Retain all available sites for the moment. Their endpoint height lies between a fixed positive multiple of pS₀ and pS₀, and their maximum cardinality is comparable to p². As before, the lower site estimates suffice throughout the stage up to constants.

Let N(X) denote the number of the available **new** sites at or below X, and let W be the maximum of N(X)/X^{1/h} over positive X. Then W≥w_h for some constant depending only on h; for instance w_h=G^{−1/h}/4 works for all sufficiently large stages using at least half the outer sites. W is also bounded above uniformly. The maximum occurs at a macroscopic height along any sequence of stages, in the sense that its ratio to pS₀ is bounded away from zero. Indeed the interval estimate and the subfield size bound in SubfieldMomentProfiles.md give uniformly vanishing new critical ratio if X/(pS₀)→0 and X≥R; before R there are no new sites.

Fix 0<c≤w_h. Visit available new sites in increasing order and retain exactly the increments of floor((c/W)k) as k goes from 1 to the full count. Every initial prefix then retains c/W times its former count up to one. The thinning ratio is bounded below by a positive constant depending only on h,c. This preserves the whole lower-growth estimate at sufficiently large heights and keeps a dense endpoint for the next stage. Across a stage the maximal new-site ratio approaches c, by definition of W and the negligible rounding. At macroscopic heights the old count is o(X^{1/h}). At intermediate heights where X/(pS₀)→0 the new-site ratio is o(1), while the old ratio never exceeds its preceding endpoint ratio. This proves the exact c for the full set. At X=floor(p^{h+2/h}) the affine Vandermonde upper bound still gives the matching logarithmic trough. The finite maximality gadget still applies: for d in [K E,2K E], the two maps y+d,y+2d are injective into [0,5KE], so the sum of the excluded counts is at most 10(δ_h+o(1))KE<KE for large E. The gadget conclusions and costs are unchanged.

## A host arbitrarily close to density one that forbids even one full profile

For 0<ε<1/2 omit all integer sites in [2^k,(1+ε)2^k] for every sufficiently large k. The upper density of the omitted sites is at most 2ε: for 2^n≤X<2^{n+1} their total count is at most ε(2^{n+1}−1)+O(n), and division by X gives the assertion. The resulting host has lower density at least 1−2ε.

At any sequence of macroscopic observation heights X_n→∞ choose k_n with X_n/4<2^{k_n}≤X_n/2. Along a subsequence the left endpoint ratio tends to some t∈[1/4,1/2]. Every compact subinterval of (t,(1+ε)t) is eventually empty in the scaled host. Therefore **any** weakly convergent sequence of nonnegatively weighted measures supported on host sites scaled by 1/X_n has a limit vanishing on that nonempty interval. In particular a positive constant density on [0,1] cannot arise for any subset, any counting normalization, or any additive order. Taking ε arbitrarily small establishes the claimed distinction between peak/lower-growth transference and universal full profiles.
