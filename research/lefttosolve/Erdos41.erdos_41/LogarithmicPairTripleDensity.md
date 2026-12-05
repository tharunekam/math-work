# Logarithmic density of the actual pair and triple sumsets

Write hA for the set of sums of h entries of a finite or infinite nonnegative integer B₃ set A, allowing repeated entries. For X≥1, Y>X, put W=log(Y/X). Uniformly in A, X and Y as W tends to infinity,

    limsup (1/W) ∫_X^Y |3A∩[0,t]|/t · dt/t < 0.117744,
    limsup (1/W) ∫_X^Y |2A∩[0,t]|/t^(2/3) · dt/t < 0.408921.

Hence the first bound also holds for the ordinary upper logarithmic density of 3A, and for its upper logarithmic Banach density. Both conclusions allow the sets to change with the intervals. They concern averages on long logarithmic intervals. A bound for an individual physical endpoint requires a separate argument.

We use the physical stationarity and strict intensity theorem in [PhysicalLogOccupationBound.md](PhysicalLogOccupationBound.md), based on the nonproduct pair inequality of [PairWeightedCubicHorizon.md](PairWeightedCubicHorizon.md). Put

    C₁ = (4/3)(∫₀¹(1−x²+x⁴)^(−1/2) dx)²,  J=√(6C₁),
    I=3J,  C=2π/√3,  d₀=(√2/I)^(2/3).

## Stationary pair and triple intensities

Sample log R uniformly on the physical intervals above and pass to any subsequential limit of μ_R=R^(−1/3)Σ_(a∈A)δ_(a/R). The limiting μ is atomless with μ([0,x])≤C' x^(1/3). Its dilation law is stationary. Push x^(−1/3)dμ(x) forward under u=log x to form σ. Its unit-interval masses are uniformly bounded, Eσ=d du, and d≤d₀−η with absolute η>0. For h=2 or 3 define σ_h analogously from s^(−h/3)d(μ^{*h})(s), and let its intensity be d_h. Local mass bounds for σ_h are also uniform, since μ^{*h}([0,x])≤μ([0,x])^h.

Vague convergence of μ_R on compact intervals implies convergence of its convolution powers there, since the measures are nonnegative and supported in [0,∞). Endpoints cost no atoms in the limit. The nontrivial repeated-index terms among h-tuples contribute O(R^((h−1)/3)) at height O(R), uniformly, and B₃ gives exactly h! ordered representations at each sum with distinct indices. For h=2 this also follows by appending the same entry to any pair equality. Thus the moving weighted sum over distinct hA, with weight s^(−h/3), has subsequential intensity d_h/h!. Integration by parts gives the moving normalized counting mean 3d_h/(h·h!). Both boundary terms are O(1/W).

For any compact shell [1,eᴸ], form the pair measure ω which sums two vertices a,b in that shell with weight ((a^(−1/3)+b^(−1/3))/2)^(1/2). The nonproduct inequality of the cited works gives

    ‖ω‖₂² ≤ 2σ([0,L]).

Here and below the L² norm is of the Lebesgue density. The weight is at least 2^(1/6)(a+b)^(−1/6) by convexity. It follows that σ₂ has a nonnegative stationary density g with

    E ∫₀¹ g(u)² du ≤ 2^(2/3)d.                                      (1)

For details first keep only pairs with |log(a/b)|≤T. If u=log(a+b)∈[T+log 2,L] both vertices belong to the shell. The truncated logarithmic density is bounded there by 2^(−1/6)e^(u/2)ω'(eᵘ), whose squared integral is at most 2^(2/3)σ([0,L]). Take expectations, divide by the interior length and let L→∞. Monotone convergence in T proves (1), including absolute continuity globally. Stationary evaluations of densities at 0 in what follows mean expectations integrated over one unit shift.

Factor the triple into its first pair sum and last vertex. For a pair log sum u and last log vertex v, the normalized total weight relative to σ₂⊗σ is

    κ(v−u) = exp((v−u)/3)/(1+exp(v−u)).

The final log coordinate is u+log(1+exp(v−u)). Define H(u)=∫κ(v−u)dσ(v). Then

    d₃ = E ∫₀¹ g(u)H(u) du.                                          (2)

Indeed, first impose |v−u|≤T. Sending these pairs to u or to the ultimate log sum gives the same expected mass per unit log length: the displacement is bounded by log(1+eᵀ) and the two boundary strips have bounded expected mass independently of the sampling length. Remove T by monotone convergence. This is valid even if μ is the zero tangent on some realizations.

## Comparing the two Fourier kernels

Testing the same ω with s^(−1/2) gave the following positive kernel energy in [PhysicalLogOccupationBound.md](PhysicalLogOccupationBound.md):

    K(u)=[2(2cosh(u/3)−1)]^(−1/2),  ∫K=I,
    limsup_(L→∞) E ∫_[0,L]² K(u−v)dσ(u)dσ(v)/L ≤ √(2d).           (3)

The autocorrelation kernel R=κ*κ̃, with κ̃(u)=κ(−u), satisfies

    R(u)=C/(1+2cosh(u/3)),  ∫R=C²,
    R̂(ξ)=π²/(3/4+sinh²(πξ)).

For example, in R(u) set z=eᵛ and use partial fractions in (1+z)(1+eᵘz); the beta integral gives the stated continuous formula, including u=0 by a limit. Also κ̂(ξ)=π/sin(π(1/3−iξ)) in the convention with e^(−iuξ). We claim the Fourier domination

    R̂(ξ) ≤ c K̂(ξ),    c=20/7 < 2C²/I.                              (4)

Indeed the binomial expansion of K begins with (1/2)sech(u/3)^(1/2)+(1/8)sech(u/3)^(3/2) and the rest is positive definite. The transform of sech(v)^α is F_α(r)=2^(α−1)|Γ((α+ir)/2)|²/Γ(α)>0. Duplication gives F_(1/2)(r)F_(3/2)(r)=4π/cosh(πr). The arithmetic-geometric mean inequality therefore gives

    K̂(ξ) ≥ 3√π/√cosh(3πξ).

Squaring the resulting quotient bound and substituting y=2cosh(πξ) gives (8π³/9)y(y²−3)/(y²−1)². For y≥2 its maximum occurs at y²=3+2√3 by differentiation. It is strictly below (20/7)², already using π<22/7 and 1.732<√3<1.733. The second inequality in (4) follows from J<3.051 and π>3.14.

Let Z=σ−d du. Applying positivity of cK−R to Z restricted to [0,L] and taking normalized expectations gives

    E ∫₀¹ H(u)² du ≤ C²d² + c(√(2d)−Id²).                         (5)

Here the mean contribution of σ is C²d² for R and Id² for K. The stationary energy per unit length for R equals E∫₀¹H² by Fubini and translation invariance. Equivalently use the identity ∫∫R dτ dτ=‖κ̃*τ‖₂² for compactly restricted τ. The exponentially decaying kernels and bounded masses of σ on unit intervals give a uniformly bounded absolute boundary error before division by L in both arguments. Inserting (3) proves (5).

By (1), (2) and Cauchy–Schwarz,

    d₃² ≤ 2^(2/3)[c√2 d^(3/2) − (cI−C²)d³].

The polynomial in x=d^(3/2) on the right increases on [0,√2/I], strictly so since c<2C²/I. At d=d₀ this yields d₃≤2^(1/3)C d₀^(3/2). The uniform strict gap d≤d₀−η yields a uniform strict improvement. In particular the logarithmic density of the distinct triple sumset satisfies

    d₃/6 < 2^(5/6)π/(9√3 J) = 0.1177436390… .

## The pair sumset

Let Z₁=∫e^(−x)dμ(x). By the convolution formula and Eσ_h=d_h du,

    E Z₁^h = Γ(h/3) d_h,      h=1,2,3,   d₁=d.

These moments are finite by the uniform interval estimate. Cauchy–Schwarz gives (E Z₁²)²≤(E Z₁)(E Z₁³), hence

    d₂² ≤ (B(1/3,1/3)/C) d d₃.

This uses Γ(1/3)Γ(2/3)=C. The two earlier upper bounds give

    3d₂/4 < (3/4) 2^(1/6) √B(1/3,1/3) d₀^(5/4) = 0.4089208069… .

The accompanying integer-interval calculation verifies the numerical comparison, including (4). All claims here are mathematical arguments and the numeric check uses native exact integer arithmetic. No upstream theorem or kernel verification is asserted.
