# Long-range intensity correlations between disjoint physical bands

Use the bounded-cubic Fourier field Z on L²(μ) and modulation U_t f(x)=exp(2πitx)f(x) from [PhysicalSixthDefectOperator.md](PhysicalSixthDefectOperator.md). The physical probability μ is supported on [0,D]. It has no atoms. Suppose f and g are nonzero with disjoint physical supports, g bounded, and write A_f(ξ)=∫f(x)exp(2πiξx)dμ(x). The field is jointly invariant in law under simultaneous modulation. Wick covariance and fourth moments are exact. The cubic tensor norm is bounded by its Gaussian norm and the defect dominates the principal profile.

For every real t define C(t)=−Cov(|Z(f)|²,|Z(U_t g)|⁴). The mixed tensor with one f and two U_t g slots has Gaussian moment 2||f||²||g||⁴, equal to the product of its background expectations because the supports are disjoint. The principal lower bound therefore implies

    C(t) ≥ ∫ |A_f(ξ)|² |A_g(ξ+t)|⁴ dξ > 0.

Strictness uses the fact that Fourier transforms of nonzero compactly supported measures are nonzero entire functions whose real zeros have measure zero. This is a correlation at two different modulation times measured in the limiting field. Exact untruncated ordered sixth moments of the finite rows still agree with the Gaussian combinatorics.

For every such f,g, C(t) tends to zero at infinity. To see this, set X=|Z(f)|²−||f||². Its modulation covariance is |widehat(|f|²μ)(s)|² by Wick fourth, so its spectral measure is (|f|²μ)*~(|f|²μ), up to reflection. It is absolutely continuous: μ*~μ is absolutely continuous by the finite quartic packing bound in [WeightedQuarticTangents.md](WeightedQuarticTangents.md), and the pushforward of |f(x)|²|f(y)|²dμ(x)dμ(y) is absolutely continuous with respect to this same convolution. The modulation action on the canonical field law is strongly continuous on L²: this holds on bounded continuous cylinder observables by the linear L² continuity of U_t, and such observables are dense. Its mixed spectral measure with any bounded observable Y is absolutely continuous by spectral-projection Cauchy–Schwarz. Its Fourier transform vanishes at infinity. Truncate |Z(g)|⁴ in L^(3/2), use X∈L³ (sixth moment bound) and translation invariance to conclude uniform convergence of those correlations to −C(t).

If fμ has a nonzero singular part then C has infinite integral. A finite measure with square-integrable transform must have an L² density by Plancherel. Thus ∫|A_f|²=∞, and Tonelli against the nonzero |A_g|⁴ lower bound gives the claim. This conclusion does not use any quantitative regularity estimate for the singular mass.

## An explicit failure of Lᵖ for every p below three

Suppose the row is cubically bounded at all ranks. For some positive constants a,b one has a u^(1/3)≤μ([0,u])≤b u^(1/3) on sufficiently small u. The lower bound follows from the ordered cubic deadlines, and the upper from local distinct triple-sum packing. Take a small r>0 for which there is positive mass to the right of r, fix a nonzero bounded g supported there, and take f nonnegative, supported in (0,r]. Since ∫_(−B)^B |A_g(ξ)|⁴dξ>0 for some B, the lower convolution gives for T≥2B

    ∫_(−T)^T C(t)dt ≥ c_g ∫_(−T/2)^(T/2) |A_f(ξ)|² dξ
                     ≥ c'_g T ( ∫_[0,1/T] f dμ )².

For the second inequality integrate the triangular Fourier weight (1−2|ξ|/T)_+ on the indicated interval. Its inverse transform is (T/2)sinc²(Tz/2), nonnegative everywhere and at least 2T/π² on |z|≤1/T. Nonnegativity of f lets us restrict the pair integral to [0,1/T]².

For f=1_(0,r] this yields ∫_(−T)^T C≳T^(1/3). In fact ∫_(−T)^T C(t)^(3/2)dt≳log T. Integrate the cumulative inequality against s^(−4/3) for T₀≤s≤T and exchange the integrals. The result bounds log T from above by a constant multiple of ∫_(−T)^T C(t) max(T₀,|t|)^(−1/3)dt. Hölder with conjugate exponent 3 gives the claimed logarithmic divergence.

One fixed f forces a stronger exclusion. On 0<x≤r choose

    f(x)=x^(−1/6)/(8+log(r/x)).

It is nonincreasing in x on this interval and belongs to L²(μ), since the contribution of its k-th dyadic annulus to its squared norm is O((1+k)⁻²) by the upper cubic-root estimate. Normalize it if desired. The lower cubic-root estimate and monotonicity give ∫_[0,1/T] f dμ ≳ T^(−1/6)/(1+log T). Hence

    ∫_(−T)^T C(t)dt ≳ T^(2/3)/(1+log T)².

For 1≤p<3, membership of C in Lᵖ would bound this by O(T^(1−1/p)), a smaller power. Thus the modulation of one fixed broad observable has a decaying cross-correlation with one fixed narrow observable that lies in no Lᵖ for 1≤p<3. The principal lower kernel itself is in L³ by Young's inequality: |A_f|² belongs to L³ by the sixth extension bound and |A_g|⁴ belongs to L¹ by the bounded-weight fourth extension estimate. Thus an endpoint L³ obstruction, if true of the full field, would require additional information.

All statements here are necessary conditions for the limiting field. They exclude a model with integrable (and in the last case any subcubic-power-integrable) cross-covariances of these observables. They do not exclude general stationary nonlinear fields.

