# An endpoint phase penalty in the logarithmic White correction

Worker w34, Erdős 241. Put ρ=π⁶/262144. In the notation of RESEARCH_BOUNDARY_DEFICIT_SPECTRAL_CUSP.md the unrestricted finite interval bound improves to

    limsup [|A|−(2N/c)^(1/3)]/log N ≤ (2/(9π√c))(1−ρ²)^(1/4).          (1)

The relative factor is about 0.9999966375. This refines the subleading term and leaves the coefficient-one asymptotic open.

## A quantified lower bound for the endpoint masses

As in the preceding manuscript it suffices to work at scalar saturation, since any sequence with |A|≥(2N/c)^(1/3) saturates in its leading ratio. Let G=μ̂, F=|G|⁴, r=g*g̃ and h=d(μ*μ*μ̃)/dx, with μ on [0,1]. Write a=c/(4π²). The exact cusp gives vague convergence

    R² F(Rx) dx → a dx/x²       away from 0.

The dyadic estimate ∫_(T≤|ξ|≤2T)|G|³=O(T⁻¹/²) holds for T≥1. For the nonnegative function w(x)=min(2,2π|x|), these facts imply

    limsup_(R→∞) ∫ w(x) |√R G(Rx)|³ dx
       ≤ a^(3/4) ∫ w(x) |x|^(−3/2) dx = 16√π a^(3/4).

Indeed, first partition a compact region separated from zero into intervals J and apply Hölder on each, bounding the integral by sup_J(w) |J|^(1/4) [∫_J R² F(Rx) dx]^(3/4). Vague convergence applies at all interval endpoints. Refine the partition. The discarded shells |x|>L contribute O(L⁻¹/²), and those |x|<η with |Rx|≥1 contribute O(√η), by the dyadic L³ bound. The region |Rx|<1 costs O(R⁻¹/²), since |G|≤1.

Fourier inversion for h and |1−exp(2πix)|≤w(x) now give

    limsup_(s↓0) |h(−s)−c|/√s ≤ (4√2/π)c^(3/4).

Use h(0)=c and the positive unmatched marginal supported on [0,s] to bound d(s) by μ([0,s]) times sup_(0≤u≤s)(c−h(−u))/c. Since d(s)∼s/2, this proves

    liminf_(s↓0) μ([0,s])/√s ≥ κ,       κ=π c^(1/4)/(8√2).            (2)

Initially the comparison holds for almost every s; approaching from smaller such shifts and using monotonicity gives the displayed full liminf. Reflection gives the same right-endpoint bound.

## The high-frequency phase cannot be uniform

Let A(s)=∫_0^s r(2−u)du. By symmetry this is the probability that the sum of four independent μ-points is at most s. The uniform interval upper bound from the preceding manuscript gives A(s)=O(s²). In the other direction,

    liminf_(s↓0) A(s)/s² ≥ κ⁴π²/32.                                   (3)

For any κ'<κ the endpoint distribution function is at least κ'√s for all sufficiently small s. Compare each variable by the quantile coupling with a law having distribution function κ'√t up to a small fixed cutoff, then constant until a final jump beyond [0,1]. It is stochastically larger than μ. Its fourfold sum below the cutoff has probability (κ'/2)^4 times the integral of (x₁x₂x₃x₄)^(−1/2) on xᵢ>0, Σxᵢ≤s. The beta integral there is π²s²/2. Taking κ'↑κ proves (3).

The support of r is [−2,2] and r is continuous, so r(2)=r(2+s)=0 for s>0. The translated Fourier identity is exact:

    ∫ cos(4πξ)[1−cos(2πsξ)]F(ξ)dξ=−r(2−s)/2.

Integrate over 1/R≤s≤s₀ with weight s⁻², for small fixed s₀>0. If

    J(R)=∫_(1≤|ξ|≤R) |ξ| F(ξ) cos(4πξ)dξ,

the resulting spectral integral is π²J(R)+O(1). To justify the uniform error, the full positive-s kernel is ∫_0^∞[1−cos(2πsξ)]ds/s²=π²|ξ|. Its missing upper tail is at most 2/s₀. The missing lower tail on |ξ|≤R is O(ξ²/R), whose F-integral is O(1) by ∫_(|ξ|>T)F=O(1/T). The retained kernel on |ξ|>R is at most 2R and costs O(1) there. Removing |ξ|<1 also costs O(1).

Integration by parts of ∫_(1/R)^s₀ s⁻²dA(s), using (3) and the bounded lower endpoint term R²A(1/R), gives

    limsup J(R)/log R ≤ −κ⁴/32 = −ρ q₀,       q₀=c/(2π²).

At the same time ∫_(1≤|ξ|≤R)|ξ|F(ξ)dξ ∼ q₀ log R. Apply weighted Cauchy–Schwarz for ∫|G|² with the positive weight |ξ|[1+ρ cos(4πξ)]. The complementary weight has integral [2/√(1−ρ²)] log R+O(1) on the two-sided frequency interval: average the smooth periodic function 1/[1+ρ cos(4πξ)] and bound the mean-zero primitive. Thus

    limsup (log R)⁻¹ ∫_(|ξ|≤R) |G(ξ)|²dξ
       ≤ √(2q₀)(1−ρ²)^(1/4).

The box-multiplier tail is O(1) as before. The finite smoothing inequality gives (1).

## Check against the published endpoint trial

Andrew Rechnitzer’s 101-term trial uses a leading normalized arcsine coefficient a₀ and Bessel modes of higher order. For a genuine minimizing profile having the corresponding Fourier expansion G(t)=a₀J₀(πt)+O(|t|⁻³/²) in centered coordinates, the Bessel asymptotic gives ∫_(|t|>R)|G|⁴ ∼ 3a₀⁴/(π⁴R). Under saturation the preceding cusp therefore forces c=6a₀⁴/π². Computing 6a₀⁴/π² from the printed finite-trial coefficient in Appendix A agrees with all 128 common decimal places of the rigorous enclosure of c in Theorem 1. The finite trial and the exact optimizer have not been identified. The comparison supplies a numerical check on the tail normalization. Reference: Andrew Rechnitzer, *The first 128 digits of an autoconvolution inequality*, arXiv:2602.07292, equations (26), (27), (32), Theorem 1 and Appendix A, https://arxiv.org/html/2602.07292v1 .
