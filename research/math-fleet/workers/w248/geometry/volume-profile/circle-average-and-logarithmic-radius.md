# A logarithmic window for every mode and the signed diameter

For the original marked SL₂(Z/n) let a_n be the first median sphere radius, D_n the diameter and m_n **any** mode. Using natural logarithms, the following hold uniformly over the principal levels:

    (3/log φ)log n − O(1) ≤ a_n, m_n ≤ (9.223+o(1))log n,
    D_n ≤ (18.446+o(1))log n.

In addition, every occupied pair i<j≤a_n with gap at least 26 satisfies g_i<g_j, and every pair a_n≤i<j≤D_n with gap at least 31 satisfies g_i>g_j. In particular m_n lies in [a_n−25,a_n+30]. Every subsequence with gaps at least 31 is unimodal, and adjacent unimodality is equivalent to the absence of a plateau valley on at most 56 consecutive original ranks. The median sphere contains at least 997N/40000 of the N elements. These are the actual signed ranks. The general claim for consecutive radii remains open.

The two ingredients that improve the radius upper bound are a size-dependent expansion for sparse **signed** sets and a polynomially large ball from the proved consecutive-growth prefix. Applying a fixed near-half expansion rate throughout misses this improvement.

## Hyperbolic circle averages give a stronger perimeter profile

On the finite-area principal modular surface normalize area to probability. Take R=log 81, and let A_R average the endpoint of a uniformly directed length-R geodesic. On the nonconstant spectrum the scalar multiplier is at most φ_s(R) with s=25/64. Indeed the Kim–Sarnak gap λ≥975/4096 puts the real complementary parameters in [25/64,39/64] and the tempered parameters on 1/2+iℝ. The spherical multiplier is the uniform angular average of (cosh R+sinh R cos θ)^(−s). It is symmetric in s and 1−s, equivalently by the regular radial eigenfunction ODE with eigenvalue s(1−s). For real s the integral is log-convex. For tempered parameters its absolute value is at most the integral with real part 1/2. This controls the complementary and continuous spectrum as well as tempered eigenvalues. The finite-covolume circle-operator spectral description is in Sections 2.5–2.7 of Golubev.

[Golubev, On the support of a non-autocorrelated function on a hyperbolic surface](https://arxiv.org/pdf/1908.11613) · [Sarnak, Fields Institute Lectures, equation (25)](https://web.math.princeton.edu/sarnak/SarnakFieldsNotes.pdf)

If E has area fraction p, the probability that a stationary geodesic of length R has endpoints on different sides is
2(p−⟨1_E,A_R 1_E⟩) ≥ 2[1−φ_s(R)]p(1−p). On smooth functions, the mean absolute difference of endpoint values is bounded by the integral of the absolute directional derivative along the segment. Invariance of Liouville measure under geodesic flow and the mean value 2/π of |cos θ| bound this integral by (2R/π) times the normalized integral of the gradient norm. Approximation of a finite-perimeter set, or smooth rounding of the compact tile unions, gives the same bound for its normalized perimeter. Consequently

    Per(E)/area(surface) ≥ 2h p(1−p),      h=407/2000=0.2035.

For the exact numerical inequality, u=tanh(R/2)=40/41 and cosh(R/2)=41/9. Expanding the two conjugate factors of |1+u exp(iθ)|^(−2s) and integrating gives the positive series

    φ_s(R) = (9/41)^(25/32) Σ_(j≥0) [(s)_j/j!]^2(1600/1681)^j.

After j=120 the subsequent term ratios are ≤1600/1681. The prefactor is <0.305855 by integer powers, the entire sum is <1.40737, and log 81<4.39446. The exact checker verifies π[1−φ_s(R)]/(2R)>407/2000, with no numerical quadrature.

## Signed expansion, including sparse sets

Use the exterior-tile rounding and signed full/some-fiber variance calculation of volume-profile-and-strict-ranks.md at 970c378e36823515b6ed61c8c83e591af380d3a8. For any truncation height Y used below, set V=π/3, U=V−1/Y, and take rational bounds

    A≤2hU−1/Y,   B≥2hU²/V,   L≥log(2Y/√3).

If x=|A_set|/N≤1/2 and y=|∂⁺A_set|/N, the same tile argument gives

    [L+max(0,2Bx−A)]y+5By² ≥ x(A−Bx).

At Y=16 take A=0.33827, B=0.37686, L=2.91644. Substitution gives

    y ≥ x R(x),       R(x)=0.1152−0.1307x.

Precisely, the two cubics A−Bx−[L+m(2Bx−A)]R(x)−5BxR(x)², for m=0,1, have positive Bernstein coefficients on all four intervals of length 1/8 in [0,1/2]. At Y=12 the rational test gives the additional direct bound y≥(47/400)x for x≤1/10000. Here 2Bx≤A and it suffices to check Lk+5B·10⁻⁴k²<A−10⁻⁴B with k=47/400. The second truncation matters only for the logarithmic radius estimate.

The transfer from volume to individual ranks works with the increasing map v↦v[1+R(v)]. Reuse the rational inverse iteration from the earlier paper. Starting at u₀=1/2 choose u_j by rounding the inverse upwards to the grid 10⁻⁹. Then K_t=R(1/2)∏_(j=1..t)(1+R(u_j)) is a lower bound for the final boundary rank divided by the volume t steps earlier, provided the volume immediately before the boundary is at most half. The finite certificate gives K₂₅·606/233>1, K₂₇·87835/39304>1, and 2424K_(i+14)>g_i at each integral i=0,…,10.

For n≥67 the integral radius-11 ball injects, B₁₁=2424, and B_i≥(606/233)g_i for i≥11 by the consecutive Fibonacci ratio. The first comparison follows after 25 ball steps. For the other side, T_(j−3)≥(87835/39304)g_j by the three successive predecessor bounds 21/34, and 27 backward steps end at T_(i+1) when j−i≥31, or start at an even larger tail. Their exterior lies in rank i. For n=2,…,66 the attached program explicitly reconstructs the complete signed layers and tests both inequalities relative to the actual first median. The finite plateau and median-mass conclusions follow as before since R(1/2)=997/20000, with xR(x) decreasing near 1/2. The stock Lean source includes the integer series and prefactor bounds, all 32 Bernstein signs, and the two arithmetic rank-transfer implications under explicit growth-chain assumptions.

## From the proved initial ranks to the diameter

Take c=5.3374 and r=⌊c log n⌋. The all-prefix congruence estimate proves a power-saving relative approximation to the integral projective ball throughout this range, and hence |B_r|≥n^(c log φ−o(1)) in the original signed group. The power-saving comparison, stronger than strict increase alone, is essential here. Since N=n³∏_(p|n)(1−p⁻²) lies between n³/ζ(2) and n³, log N=3log n+O(1).

[Certified Lyapunov input and all-prefix counting](../lyapunov-prefix.md) · [Congruence accounting](../../structure/congruence-counting/typical-prefixes.md)

Until the ball exceeds N/10000 each step multiplies its size by at least 447/400. After this, the fixed half-volume expansion rate 997/20000 reaches the first median in O(1) further steps. If the ball has already reached either threshold the corresponding upper bound still applies. Therefore

    limsup a_n/log n ≤ c + (3−c log φ)/log(447/400) < 9.223.

There is also a finite version. Any independently certified ball lower bound |B_r|≥M>0 gives
a_n≤r+ceil(max(0,log(N/(10000M)))/log(447/400))+ceil(log(5000)/log(1+997/20000)).
One may take the full integral ball when n>2H_r for the exact integral entry envelope H_r, or use any directly verified finite signed ball. The two ceilings count steps to each density threshold. The exact rational checker uses log φ>0.48121 and log(447/400)>0.11108. The integral upper bound |B_d|=O(φ^d) gives the converse a_n≥(3/log φ)log n−O(1). The mode bounds follow from the explicit uniform offsets. Since a closed ball of radius a_n+1 contains strictly more than half of G (or is already all of G), every translate meets it. The triangle inequality gives D_n≤2a_n+2, proving the diameter bound. All fixed quantiles strictly between zero and one share the same asymptotic upper bound, since the half-volume expansion along upper tails bounds their distances above the median by a constant depending only on the quantile.

As an adjacent-rank consequence, the earlier sharp post-collision growth factor implies at least (3/log φ)log n−O(1) strict rises by the median: the median rank has positive volume fraction, and its size after I strict rises is ≤6φ^I. Thus at least (0.6759−o(1)) of the premedian comparisons rise strictly. In the interval starting after ⌊5.3374 log n⌋ the corresponding lower fraction is at least 0.2308−o(1). These count actual adjacent increases without asserting their contiguity past the proved prefix.
