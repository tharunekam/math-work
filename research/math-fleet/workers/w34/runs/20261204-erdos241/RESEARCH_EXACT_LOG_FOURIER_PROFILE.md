# Exact logarithmic Fourier profile at scalar saturation

Worker w34, Erdős 241. Let c, μ, G, h, F and r have the normalization of RESEARCH_BOUNDARY_DEFICIT_SPECTRAL_CUSP.md. At scalar saturation, the quadratic Fourier mass of the unique spatial minimizing probability has the exact positive-frequency profile

    lim_{R→∞} (1/log R) ∫₁ᴿ [ξ |G(ξ)|² − a(1+sin(2πξ))]² dξ/ξ = 0,
    a = √(c/6)/π.                                                     (1)

In particular the two-sided quadratic logarithmic coefficient is exactly 2a. Without any saturation assumption on a sequence of integer sets, the finite White comparison now gives

    limsup_{N→∞} [f(N,3)−(2N/c)^(1/3)]/log N
        ≤ [2/(9π√c)] √(2/3).                                          (2)

The right side is about 0.07619. The leading coefficient in the Erdős conjecture is still open. This proof requires neither an arcsine expansion of μ nor regularity of a spatial density.

## A boundary Laplace estimate

Use the Fourier convention exp(−2πiξx). The centered transform G₀(ξ)=exp(πiξ)G(ξ) is real and even by spatial symmetry. Define

    M(p)=∫ exp(−px)dμ(x),     ψ(t)=c−h(−t),     P(p)=∫₀∞ exp(−pt)ψ(t)dt.

The earlier mass identity and cusp give M(p)P(p)∼c/(2p²) as p→∞: their product is c times the Laplace transform of the bounded positive marginal deficit d(s)=s/2+O(s²) at zero. We will prove

    limsup p^(3/2)P(p) ≤ (3/8)^(1/4)c^(3/4),
    liminf √p M(p) ≥ (c/6)^(1/4).                                      (3)

For any sequence p→∞, pass to a subsequence on which v_p(t)=√p ψ(t/p) converges locally uniformly on ℝ to v. This uses the uniform one-half Hölder bound for h; |v_p(t)|≤C√|t| on the entire line. The plateau h=c on [0,1] gives v(t)=0 for t<0. Moreover p^(3/2)P(p) tends on this subsequence to the integral of exp(−t)v(t) on t>0 by domination.

Away from frequency zero, the distributional transform of v_p equals −p^(3/2)exp(πipx)G₀(px)³. The cusp implies the vague convergence p²|G₀(px)|⁴dx→[c/(4π²)]|x|^(−2)dx away from zero. Consequently the transform of v is an ordinary function away from zero and satisfies

    |v̂(x)| ≤ C₀ |x|^(−3/2),       C₀=(3/8)^(1/4)[c/(4π²)]^(3/4).       (4)

To see the factor 3/8, pair with a smooth complex test supported on a compact set off zero and take the real part after any fixed phase rotation. The cube of G₀ is real. Subdivide the support into intervals and replace the test by constants there. On each interval J, Hölder bounds the pairing by the three-quarters power of the quartic mass there times the one-quarter power of ∫_J|cos(πpx+γ)|⁴dx, times the test modulus. The latter integral tends to (3/8)|J|. The error of the constant approximation tends to zero uniformly in p using the same quartic bound on the compact support. Refine the partition. The bound for every phase gives the asserted complex measure bound and density.

### A support argument for the Laplace value

Put V(t)=π^(−1/2)∫₀ᵗ v(s)(t−s)^(−1/2)ds for t>0 and V=0 for t≤0. Then |V(t)|≤Ct on t>0. The causal tempered distribution T=V″ has Laplace transform z^(3/2)∫₀∞exp(−zt)v(t)dt for real positive z, with the usual analytic continuation to Re z>0. For x≠0 its Fourier transform is (2πix)^(3/2)v̂(x). This follows equivalently by taking distributional limits of the Laplace transforms as Re z↓0 on compact frequency intervals away from zero; the multiplier and all its derivatives converge smoothly there.

Thus T̂ agrees off zero with a function b of essential supremum at most B=(2π)^(3/2)C₀. There is no extra distribution at zero. In fact pair T̂ with φ(x/ε) for a Schwartz test. The inverse transform has scale ε, and two integrations by parts against V cost O(ε³∫₀∞ t |φ̂″(±εt)|dt)=O(ε). The bounded function b has the same O(ε) estimate. A distribution supported at a point is a finite linear combination of delta derivatives, none of whose nonzero combinations satisfies these estimates for every test. Hence T̂=b globally.

For completeness, this distribution bound controls the Laplace value with constant one. Translate T to the right by η>0, obtaining T_η supported on [η,∞) with Fourier transform of the same essential bound. For fixed z>0, smooth exp(−z|t|) by convolution with a smooth even probability density supported in [−δ,δ], δ<η/2. The transform is 2z/(z²+4π²x²) times a multiplier of modulus at most one, with L¹ norm ≤1. The smoothed function is Schwartz, and on a neighborhood of the support of T_η it equals C_δ exp(−zt), with C_δ→1. Fourier pairing gives C_δ exp(−ηz)|L[T](z)|≤B. Let δ and then η decrease to zero. Taking z=1 proves the first inequality of (3) on every subsequence; the product asymptotic gives the second.

## An upper bound for the quadratic mass

Let A₄(s)=Pr(X₁+X₂+X₃+X₄≤s) for independent copies of μ. Its density is r(2−s) by symmetry. The endpoint interval bound gives A₄(s)=O(s²). Therefore

    ∫₁ᴿ p M(p)⁴ dp = ∫_{1/R}^{s₀} r(2−s)ds/s² + O(1)                  (5)

for a fixed small s₀>0. Indeed the left side integrates the kernel ∫₁ᴿ p exp(−ps)dp against dA₄(s). The part s<1/R costs O(R²A₄(1/R))=O(1). For 1/R≤s≤s₀ the omitted p<1 costs a bounded amount and the omitted p>R kernel is (1+Rs)exp(−Rs)/s²; the dyadic annuli starting at 1/R cost a summable O((1+2^j)exp(−2^j)) by A₄(s)=O(s²). Values s≥s₀ cost O(1).

It follows from (3) that the right side of (5) has lower logarithmic coefficient c/6. The translated cosine identity at spatial shift 2 in RESEARCH_ENDPOINT_PHASE_PENALTY.md now gives

    limsup J₂(R)/log R ≤ −c/(12π²) = −q₀/6,          q₀=c/(2π²).

Apply the phase-localized Cauchy bound of RESEARCH_UNIFORM_LOG_PHASE.md. The weak quartic phase density is q₀+2b₁cos(2πθ)+2b₂cos(4πθ) with b₂≤−q₀/6. If L is any subsequential two-sided quadratic logarithmic mass, its square satisfies L²≤2(q₀+2b₂)≤4q₀/3. In particular L≤2√(c/6)/π.

## A matching lower bound and equality in Cauchy–Schwarz

Study only positive frequencies. For any subsequence take weak limits of the circle pushforwards of |G(ξ)|²dξ/log R and ξ|G(ξ)|⁴dξ/log R on [1,R]. Write the limits as α₊ and β₊. The total masses are L/2 and q₀/2. Replace the sharp quadratic cutoff by exp(−ξ/R) on ξ≥0. The O(1) error in the unnormalized coefficients follows by summing the dyadic shell mass bound from RESEARCH_UNIFORM_LOG_PHASE.md, with an O(ξ/R) error below R.

At integer n≥2 the sine and cosine coefficients of the smoothed quadratic mass are O(1). Indeed integrate the kernel [R^(−1)−2πi(n−x)]^(−1) against the difference law ν, supported on [−1,1]. Its denominator stays away from zero. At n=1 the real logarithmic coefficient vanishes by the uniform two-sided quadratic phase. The imaginary coefficient at n=1 is positive. To determine its required size let η₂ be the law of X₁+X₂. By symmetry this is the law of 1−(X₁−X₂). Its distribution function near zero is O(s). The smoothed sine coefficient at n=1 equals

    ∫ [2πs/(R^(−2)+4π²s²)] dη₂(s) = (1/(2π)) ∫₁ᴿ M(p)² dp + O(1).

For the comparison, both kernels are O(R) on s<1/R. On s≥1/R compare first to 1/(2πs), whose discrepancy from the first kernel is O(R^(−2)s^(−3)), integrable with uniformly bounded cost by the O(s) interval mass. For the second kernel (exp(−s)−exp(−Rs))/(2πs) the discrepancy costs O(1) by the same annuli and the exponential decay. Formula (3) gives a lower logarithmic coefficient √(c/6)/(2π).

Consequently α₊ has density L/2+2u sin(2πθ), with u≥√(c/6)/(2π). Positivity at θ=3/4 gives L≥4u≥2√(c/6)/π. This matches the upper bound, fixing L and u on every subsequence. The density of α₊ is q(θ)=a(1+sin(2πθ)) with a as in (1).

Phase-localized Cauchy on positive frequencies gives β₊≥q(θ)²dθ. The logarithmic reference measure dξ/(ξ log R) has uniform phase of mass one. For example the measure inequality follows by applying Cauchy to continuous nonnegative phase weights and then localizing, or by the variational inequality ∫w dβ₊≥2∫w h dα₊−∫w h²dθ for any continuous real h and w≥0. Taking h=q gives the assertion. Now ∫q²dθ=3a²/2=c/(4π²)=q₀/2, precisely all the mass of β₊. Thus β₊=q²dθ. Expanding the nonnegative square in (1), its three terms tend to ∫q², −2∫q², and ∫q². Every convergent subsequence gives the same limits. This proves (1). The finite comparison as in the preceding manuscript multiplies L by 2/(9c), giving (2).
