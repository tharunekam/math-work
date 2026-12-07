# A conditional prime-count law beyond the first large gap

Let Y=Σ B_p log(p/(p−1)) be the independent Euler log law with Pr(B_p=1)=1/p. Assume its distribution has a finite derivative L>0 at y. Put h=1/H and condition on Y∈y+hI, for any fixed bounded nondegenerate interval I. All exponents below use log p/log H.

Set J=(0.68,0.69], N=the number of selected primes in J, and U=(30/43,1], with count M. These intervals are disjoint. On the event N≥14, the joint finite measure of (N,M) converges to the independent ordinary Poisson laws of respective means λ=log(69/68) and ν=log(43/30), restricted to N≥14. In particular

    lim Pr(N≥14, M=0 | window) = (30/43) Pr(Poisson(λ)≥14) > 0.

Thus a specifically identified class of lower prime configurations has its ordinary conditional law even when the entire upper band is empty. It lies beyond the stopping gap of stopped-prime-group.md for every ρ>30/43. The statement does not determine the law on N≤13. Subdivision of U and extra disjoint fixed test bands with exponent strictly above 0.973·30/43 are also allowed; in proving the coarse moment use the smallest test prime if a band lies below J.

## A Fourier estimate on a fixed band

Write e(z)=exp(2πiz), w(p)=log(p/(p−1)). Consider the frequency range H^0.970 ≤ |ξ| ≤ H^1.010. On dyads Q in J, uniformly in the truncated upper endpoint, the theorem of Granville and Ramaré gives

    |Σ_{Q<n≤Q'} Λ(n)e(ξ/n)| ≪ Q (Q/|ξ|)^(1/4) (log(16Q))^(5/2).

This is Theorem 9′ of *Explicit bounds on exponential sums and the scarcity of squarefree binomial coefficients*, Mathematika 43 (1996), 73–107, https://doi.org/10.1112/S0025579300011608 . Its hypotheses |ξ|≥Q≥2|ξ|^(2/3) hold with a fixed exponent margin, since 0.68 > (2/3)·1.010 and 0.69 < 0.970. Boundary dyads may be started inside the band, or have endpoints changed by a fixed factor. Partial summation with 1/((p−1)log p), removing prime powers by O(Q^(−1/2+o(1))), gives the corresponding reciprocal-prime estimate. Replacing 1/p by w(p)=1/p+O(p^(−2)) costs O(H^(1.010−1.360+o(1))). Summing the dyads gives, with R(ξ)=(H^0.69/|ξ|)^(1/4),

    |Σ_{p∈J} e(ξ w(p))/(p−1)| ≪ H^o(1) R(ξ).

Here and below p∈J means the exponent is in J. Put v_p=e(ξ w(p))/(p−1+e(ξ w(p))). The difference from e(ξw(p))/(p−1) sums to O(H^(−0.68+o(1))). For every fixed j≥2, |Σ v_p^j| ≤ H^(−0.68(j−1)+o(1)) ≤ H^o(1) R(ξ)^j, since R≥H^(−0.08). Newton's identities now imply the ordered distinct k-tuple sum k! e_k((v_p)_{p∈J}) is O_k(H^o(1) R^k). The same argument needs no cancellation on U: for fixed counts all analogous sums are bounded by a constant by Mertens.

For fixed k≥14 and s≥0, write Z=(N)_k (M)_s with falling factorials. Independence shows that E[Z e(ξY)] equals the characteristic function of Y times the product of the ordered distinct sums in J and U. Indeed one replaces the factor ((p−1)+e(ξw(p)))/p by e(ξw(p))/p for each required mark. Only high primes are divided out. We conclude

    |E[Z e(ξY)]| ≪ H^o(1) R(ξ)^14.

At every frequency, E[Z] is bounded by a constant depending on k,s by the unconditioned factorial moments. This argument handles repeated labels within powers of the counts without treating independent copies of the same prime as independent marks.

## Comparison of two window widths

For W smooth compactly supported put W_H(x)=H W(Hx). Let T=H^0.973. Choose a smooth compactly supported signed kernel φ of integral one whose moments of orders 1 through 399 vanish. Such a kernel is a finite real linear combination of dilates of a fixed bump of integral one: invert the Vandermonde matrix of distinct dilation factors. Put φ_T(x)=Tφ(Tx). Fourier inversion gives

    E[Z W_H(Y−y)] − E[Z (W_H * φ_T)(Y−y)] = o(1).

To verify this, integrate the absolute Fourier discrepancy. Up to H^0.970 the moment cancellations give O(H^(0.970−400·0.003)), which tends to zero. Between H^0.970 and H^1.010 use the preceding estimate. Its integral is at most

    H^(14·0.69/4 + o(1)) (H^0.970)^(1−14/4) = H^(−0.010+o(1)).

Above H^1.010 use the rapid decay of the fixed transform of W evaluated at ξ/H and E[Z]=O(1): any decay order greater than 102 suffices. The estimates also hold for the negative frequencies.

After division by T and scaling space by T, W_H*φ_T tends uniformly to (∫W)φ with support contained in a common compact. The coarse window factorial moment theorem conditional-poisson-marks.md applies at scale 1/T since 0.68/0.973>30/43. In particular, against the coarse test, the limit is L (∫W) λ^k ν^s. For clarity about a band crossing log p/log T=1, at least k of the designated marks lie in J strictly below this new endpoint. In the direct factorial moment proof sum over the smallest prescribed prime in J, then use the short-interval kernel with all larger shifts bounded by O(1/p); the upper band may cross the endpoint freely. When permitting an extra lower test band, take the smallest prescribed prime in the union. Removing the absence constraint costs an additional inverse prime factor, with the same bound for a doubled shift. The compact-test bound follows by comparison with the indicator of a fixed interval. Positivity of Z allows upper/lower smooth approximation of the fine indicator, giving the stated mixed factorial moment asymptotic on the fine window itself.

Size-bias the finite conditional measure by (N)_14. Every joint ordinary moment of the biased measure is a finite combination of the preceding moments with k≥14. These are the moments of the corresponding tilted independent Poisson variables, whose moment generating function exists in a neighborhood of the origin. Moment convergence and determinacy yield weak convergence of the biased measures. Divide by (N)_14 on N≥14 (a bounded factor on the integer lattice) to recover the asserted restriction. The ordinary geometric path law alone gives no estimate for this event. The same restricted law holds for the Euler prefix through H by the o(h) symmetric-difference comparison in stopped-prime-group.md, since its conclusion concerns bounded event indicators.

## Consequence for the arithmetic entropy test

On the event N≥14, M=0 the earlier stopped group is empty for every ρ>30/43, but the selected prefix label m has log m/log H≥14·0.68=9.52. At a nonattained rational center, all fourteen distinct primes also divide the reduced prefix denominator d outside a power-negligible exceptional window set: this follows from high-mark-adaptive-congruences.md, since their exponents exceed 1/2. The estimate holds for the full-law and prefix windows. The previous entropy proof used only a lower bound 1−o(1) on this empty-group event. Keeping the disjoint gain here and then letting ρ decrease to 30/43 improves its liminf lower bound from 780/2749 to

    780/2749 + (213/25) (30/43) Pr(Poisson(log(69/68)) ≥ 14).

The nonattained-rational lower bound for E[log d]/log H is one plus that constant. One may replace the Poisson tail by its single k=14 term if a closed elementary lower bound is desired. The positive correction is very small. The principal gain is the distributional conclusion past a gap. It treats a rare class and does not rule out a finite positive derivative.
