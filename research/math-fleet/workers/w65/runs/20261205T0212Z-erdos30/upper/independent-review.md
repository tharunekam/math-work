# Independent check of the W65 ordered-difference bounds

The affine and single-lag random constructions satisfy the constraints stated in the two W65 notes. A fixed set of differences from two different lags violates the random construction. The same calculation for a growing number of lags gives a stronger necessary condition on actual Sidon rulers.

## The two constructions

For lag blocks of sizes K−1 through 1 the cumulative cardinalities and weights are respectively ∑(K−d) and ∑d(K−d). I recomputed both by recurrence in check_upper.py. Piecewise affine prefix sums majorize the convex minimum s(s+1)/2 exactly when the block endpoints do. The lower block threshold is therefore necessary. The reflected labels control the upper constraints, including the final singleton and K=3. Simultaneous positive and negative linear functionals can use disjoint extremes of the label interval because the number of nonzero coordinates is at most N. This proves sufficiency for the injection hull with signed weights.

The identity for K−R_h and the O(h) remainder estimate give h of order √K. At these indices the remainder in the exact identity is O(1). The constant in the fourth-root surplus is 1/√3. For the noisy model the term 2A s_h/T_h has leading term 4A/(h+1) and uniformly bounded remainder. Replacing K by K−4A in the numerator of the h-dependent term gives the claimed surplus constant √((1−√(2/3))/3). The integer ceilings change the step by O(1).

Within a fixed lag, pairs sharing a noise variable have negative covariance. Hence the simultaneous variance inequalities apply to each fixed subset in expectation, with deterministic nonnegative weights. The population inequality for a genuine ruler follows from the sorted, distinct, integer values of each lag and the pairwise sum-of-squares identity. The stronger mean-bias term must retain its cardinality multiplier.

The independent finite replay tested every sign sample and every one-lag subset for 3≤K≤9. All checks passed. It also tested the linear injection hull on each sign sample by sorting the actual difference coordinates and their reflected labels.

## A fixed two-lag test rejects the noisy model

Take every difference from lags 1 and 2, so r=2K−3. For K≥4 the directed edge-incidence sums at the mark positions are −2,−1,0,…,0,+1,+2. Their squared norm is 10. The expected unnormalized centered scatter is therefore

    (K−1)(K−2) λ²/r + (2r−10/r) A².

The integer injection bound is r(r²−1)/12. The first failing K≥4 for the stated parameters is 53, with A=11 and λ=50. The difference between the expected scatter and the required minimum is −182188/103. For λ=K−C√K+O(1) in the proposed construction, the difference is −C K^(5/2)+O(K²). Every sufficiently large sample average therefore violates this fixed two-lag requirement. This is a limit of the relaxation even when the selected subset cannot depend on the random sample.

## A deterministic inequality on all the first h lags

Let a₀<⋯<a_{K−1} be a genuine integer Sidon ruler. Choose 1≤h≤K/2, λ≥0 and any intercept u. Set

    c=(h+1)/2,    r=h(K−c),    yᵢ=aᵢ−u−λi,    σ²=(1/K)∑ yᵢ².

The r differences selected from all lags 1,…,h are distinct integers. Their centered sum of squares is at least r(r²−1)/12, including when centered at λc. Reflection of d about c gives

    ∑_{d=1}^h (K−d)(d−c)² = r(h²−1)/12.

Indeed K−d=(K−c)−(d−c), and the centered cube sum vanishes. The cross term in expanding the scatter telescopes since

    ∑_{i=0}^{K−d−1}(y_{i+d}−yᵢ) = ∑_{j=0}^{d−1}(y_{K−1−j}−yⱼ),
    2∑_{d=j+1}^h(d−c) = j(h−j).

Consequently the following finite quantitative inequality holds:

    r(r²−1−λ²(h²−1))/12
      ≤ λ ∑_{j=1}^{h−1} j(h−j)(y_{K−1−j}−yⱼ)
          + ∑_{d=1}^h ∑_{i=0}^{K−d−1} (y_{i+d}−yᵢ)²
      ≤ λ √((h⁵−h)/30) √(2K) σ + 4hK σ².                  (1)

For the second line the boundary index sets are disjoint, the weights have sum of squares (h⁵−h)/30, and each mark appears in at most 2h edges. Formula (1) holds regardless of the realization or the signs of the boundary deviations.

Consider any sequence of genuine rulers with λ=K−C√K+o(√K) and fixed C>0. Put h nearest (4C/3)√K and t=4C/3. Here

    r²−1−λ²(h²−1) = (2Ct²−t³+o(1))K^(5/2).

After dividing (1) by r K^(5/2), a bounded subsequential limit s of σ/K^(5/4) obeys

    (2Ct²−t³)/12 ≤ t^(3/2) s/√15 + 4s².

Solving the quadratic yields, for every choice of intercept,

    liminf σ/K^(5/4) ≥ C^(3/2) (√11−1)/(9√5).

Unbounded subsequences cannot lower the liminf. In particular, any actual family with K=√N+γN^(1/4)+o(N^(1/4)), γ>0, has this RMS deviation from its diameter slope λ=N/(K−1) with C=2γ. The conditional lower bound on deviation does not bound K in terms of N.

For a probabilistic relaxation with affine expected marks, each residual difference instead has zero mean. The expected cross term vanishes identically. If V is the average expected squared residual difference over the selected edges, the necessary condition strengthens to 12V ≥ r²−1−λ²(h²−1). The same choice of h implies liminf V/K^(5/2) ≥ 8C³/81. Thus arbitrarily dependent, centered perturbations bounded by O(K) also fail the growing-lag test.

This derivation uses elementary integer-spacing and variance inequalities. I have not established literature priority for this consequence.

For a general diameter gap δ=K−λ with δ→∞ and δ=o(K), take h nearest (4/3)δ. The same calculation, retaining the nonnegative λ²−1 in
r²−1−λ²(h²−1)=(r−λh)(r+λh)+λ²−1, gives the uniform consequence

    liminf σ/(√K δ^(3/2)) ≥ (√11−1)/(9√5).

Indeed divide (1) by rKδ³ and use r−λh=h(δ−(h+1)/2). This improves the coefficient √2/27 in the separately derived W65 multi-lag-variance.md RMS inequality. For the simple choice h nearest δ, the coefficient from (1) is slightly larger, (√21−1)/(8√15). I verified the telescoped scatter expansion, finite cross-term bound and deterministic variance inequalities exactly in 1,481 examples of a Sidon ruler in [0,13] and a lag cutoff.
