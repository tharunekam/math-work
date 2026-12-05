# Uniform logarithmic phase of the quadratic spectrum

Worker w34, Erdős 241. Let c be the minimum energy of the pair-sum density for probabilities on [0,1], with the normalization used in RESEARCH_BOUNDARY_DEFICIT_SPECTRAL_CUSP.md. Write ρ=π⁶/262144. The unconditional interval estimate is

    limsup_{N→∞} (f(N,3) − (2N/c)^(1/3))/log N
        ≤ [2/(9π√c)] √(1−2ρ).

The multiplier is 0.99632584155. The preceding phase estimate gave (1−ρ²)^(1/4)=0.99999663751. The improvement uses simultaneous information on the quadratic and quartic frequencies. The leading coefficient in the conjecture remains open.

## The two normalized measures

Use any threshold limit from the boundary-deficit manuscript. Denote its spatial probability by μ, its Fourier transform by G with phase exp(−2πiξx), F=|G|⁴, ν=μ*μ̃ and r the inverse Fourier transform of F. The preceding two manuscripts establish the following facts.

- The law μ is supported on [0,1], and the mass in any interval of length s≤1 is O(√s).
- The integral of F over |ξ|>R is O(1/R). The quartic logarithmic mass tends to q₀=c/(2π²) after division by log R.
- The real second phase coefficient satisfies limsup J₂(R)/log R ≤ −ρq₀, where Jₙ(R)=∫_{1≤|ξ|≤R}|ξ|F(ξ)cos(2πnξ)dξ.
- The continuous function r has support in [−2,2].

On the unit circle push forward, by ξ↦ξ mod 1, these two positive measures restricted to 1≤|ξ|≤R:

    α_R = |G(ξ)|² dξ / log R,       β_R = |ξ| F(ξ) dξ / log R.

Cauchy–Schwarz and the tail estimate give ∫_{T≤|ξ|≤2T}|G|²≤C for every T≥1. Thus α_R has bounded total mass. Its total asymptotic limsup is denoted by L. Both measures are even because μ is real.

## The quadratic phase is uniform

Replacing the unnormalized sharp quadratic cutoff by exp(−πξ²/R²) on all of ℝ changes any of its Fourier coefficients by O(1). Bound the discrepancy in the dyadic shells below R by a geometric series using 1−exp(−πξ²/R²)≤πξ²/R². Above R the Gaussian tails are summable over the same shells. Frequencies of modulus below one cost O(1).

For integer n the resulting smoothed coefficient equals

    ∫ R exp(−πR²(n−x)²) dν(x).

If |n|≥2 this expression tends to zero, since ν is supported on [−1,1]. At n=1, the event X−Y≥1−s for independent X,Y of law μ requires X≥1−s and Y≤s. The two endpoint mass bounds give ν([1−s,1])=O(s). The Gaussian integral at n=1 is consequently O(1): the region |1−x|≤1/R costs O(1), and the annuli 2^j/R<|1−x|≤2^(j+1)/R cost O(2^j exp(−π4^j)) while their outer radii are at most one. The remaining region contributes o(1). Reflection gives the same conclusion at n=−1.

All nonzero integer Fourier coefficients of α_R therefore tend to zero. On every subsequence where its total mass tends to L, α_R converges weakly to L times normalized Lebesgue measure.

## The quartic phase has only two nonconstant harmonics

For n≥3 and 0<s<1/2, the translated Fourier identity gives

    ∫ cos(2πnξ)[1−cos(2πsξ)]F(ξ)dξ
      = r(n)−[r(n+s)+r(n−s)]/2 = 0.

Integration in s on [1/R,s₀] against ds/s² gives π²Jₙ(R)+O(1)=0, by the cutoff estimate in RESEARCH_ENDPOINT_PHASE_PENALTY.md. Explicitly, the full kernel on s>0 is π²|ξ|. On |ξ|≤R its omitted low-s part is O(ξ²/R), which costs O(1) by the tail bound. The omitted high-s part is bounded. On |ξ|>R the retained kernel is O(R) and also costs O(1). Reflection rules out sine coefficients.

Pass to a further subsequence where β_R converges. Its density is the continuous nonnegative trigonometric polynomial

    p(θ)=q₀+2b₁cos(2πθ)+2b₂cos(4πθ),       b₂≤−ρq₀.

Indeed these are all its Fourier coefficients, and trigonometric polynomials are dense among continuous functions on the circle.

## Localized Cauchy–Schwarz

For every continuous nonnegative periodic test w, Cauchy–Schwarz yields

    (∫w dα_R)² ≤ (∫w dβ_R) (1/log R)∫_{1≤|ξ|≤R} w(ξ)dξ/|ξ|.

The last factor tends to 2∫w, since the mean-zero part of a periodic function has a bounded primitive. Taking the subsequence just constructed and dividing by ∫w for nonzero w gives L²∫w≤2∫wp. Localizing near any phase and using the continuity of p proves p(θ)≥L²/2 everywhere. Evaluating at 0 and 1/2 and averaging eliminates b₁, so

    L²/2 ≤ q₀+2b₂ ≤ q₀(1−2ρ).

Thus L≤(√c/π)√(1−2ρ). Insert this bound in the finite smoothing argument of the boundary-deficit manuscript. Its box-multiplier tail is O(1) by the same dyadic estimate; the change from the quadratic logarithmic coefficient L to the finite cardinality coefficient is 2L/(9c). Subsequences with nonnegative limiting excess in that argument necessarily attain scalar saturation to leading order. This gives the stated unconditional result.
