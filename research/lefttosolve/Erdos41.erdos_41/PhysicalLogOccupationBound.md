# A cap-free upper bound for logarithmically averaged cubic density

Let A range over finite or infinite integer B₃ sets. Write A(x)=|A∩[0,x]| and C₁=1.550186579303601839844… for the nonproduct constant in [the pair-weight analysis](PairWeightedCubicHorizon.md), J=√(6C₁). There exists an absolute η>0 such that uniformly over all moving physical intervals 1≤X<Y with log(Y/X)→∞,

    limsup  (1/log(Y/X)) ∫_X^Y A(x)x^(−1/3) dx/x  ≤ C₁^(−1/3)−η.

Here C₁^(−1/3)=0.86404960455762… . The same bound applies to three times the weighted sum Σ_{X≤a≤Y,a∈A}a^(−1/3)/log(Y/X). The sets may vary with the intervals. No lower growth, price cap or preexisting stationary limit is assumed.

For an increasing B₃ row aᵢ let pᵢ=aᵢ/i³. Uniformly across all finite or infinite rows and all moving rank windows [M,N) with log(N/M)→∞,

    limsup (1/log(N/M)) Σ_{M≤i<N, aᵢ>0} pᵢ^(−1/3)/i ≤ C₁^(−1/3)−η.

Thus even the power mean of order −1/3 of the rank prices exceeds C₁ by a uniform positive amount. The dispersion estimates in [the moving arithmetic-mean theorem](StationaryMeanCubicPrice.md) give an explicit improvement for the ordinary mean. The additional universal η here is obtained by compactness.

## Physical logarithmic stationarity

For physical scale R, put μ_R=R^(−1/3)Σ_{a∈A}δ_(a/R). The scaled upper interval estimate of [the tangent argument](StationaryTangents.md) is uniform even for varying finite rows. Every limit μ of these measures as R→∞ satisfies μ(I)≤C|I|^(1/3) on every finite interval. It is atomless, and the uncancelled signed triple capacity gives

    μ^⊗3{|x+y−z|<1}≤4.                                                (1)

Sample log R uniformly over [log X,log Y] as its length tends to infinity. Bounded scales have vanishing sampling probability. Compactness and translation of log time give a subsequential stationary tangent law under all normalized positive dilations. Define its log-coordinate measure σ by

    ∫f(s)dσ(s)=∫_{x>0} f(log x)x^(−1/3)dμ(x).

The law of σ is translation invariant, and every unit interval has mass bounded by a common absolute constant by the translated interval estimate. Consequently Eσ=d ds for some d≥0. This intensity is the subsequential limit of the original moving sums Σ a^(−1/3)/log(Y/X). Indeed at finite R the log-coordinate measure places mass exactly a^(−1/3) at log(a/R) for each positive a. Averaging its mass on [0,1] reproduces the original weighted mean up to O(1/log(Y/X)) from the two boundary shells. The same unit-shell mass is bounded uniformly at scales ≥1 already for the discrete measures. Atomlessness of limiting μ justifies the interval test.

## A positive kernel on log differences

For nonnegative continuous weights supported on a compact physical shell, the nonproduct pair bound applies to μ with constant two in these physical units. Namely, let ω be the image of W(x,y)dμ(x)dμ(y) under addition. If W(x,y)²≤(H(x)+H(y))/2, with the pair restricted to that shell, then ‖ω‖²₂≤2∫H dμ. The reason is the arithmetic primitive degree bound of [PairWeightedCubicHorizon.md](PairWeightedCubicHorizon.md): a fixed vertex contributes in each of four slots at most twice per nonzero lattice displacement. Its normalization by R gives constant two regardless of the shell's mass. On each compact shell the nonprimitive quadruples are O(R) and their normalized global mass is O(R^(−1/3)). Approximation gives the maximal square-root weight and the indicator of a compact shell with zero limiting mass at its endpoints. This reasoning also works for the zero tangent.

Fix L>0 and restrict both vertices to [1,eᴸ]. Set H(x)=x^(−1/3), W(x,y)=√((H(x)+H(y))/2). Test ω with s^(−1/2) on [2,2eᴸ]; its squared L² norm is exactly L. With I=[0,L], Cauchy–Schwarz gives

    ∫_{I²} K(s−t)dσ(s)dσ(t) ≤ √(2L σ(I)),                           (2)

where factoring the two weights x^(−1/3), y^(−1/3) gives

    K(s) = √(cosh(s/6)/(2cosh(s/2))) = [2(2cosh(s/3)−1)]^(−1/2).

The triple-angle identity proves the second expression. K is positive definite, and its Fourier transform is strictly positive on the whole real line. Expand K=(1/2)Σ_{n≥0} cₙ2^(−n)sech(s/3)^(n+1/2), with cₙ=binom(2n,n)/4ⁿ>0. A direct beta substitution evaluates the Fourier transform of sech(v)^α as 2^(α−1)|Γ((α+iξ)/2)|²/Γ(α)>0 at real frequencies. The series is integrably dominated, and its first summand is everywhere strictly positive in frequency. Also

    ∫_ℝ K(s) ds = 3J.

Indeed on s≥0 substitute t=e^(−s/3) and use evenness to obtain 3√2∫₀¹ dt/√(t(1−t+t²)).

Positive definiteness gives Jensen's inequality for the double integral in (2): subtract d ds from σ on I and expand the centered quadratic energy, which is nonnegative for each realization. Taking expectations in (2) and applying scalar Jensen to the right gives

    d² ∫_{I²}K(s−t)dsdt ≤ √(2d) L.

Divide by L and let L tend to infinity to obtain 3J d²≤√(2d). Thus d≤d₀=(2/(9J²))^(1/3)=1/(3C₁^(1/3)).

## Strictness from the spectral excess

If d=d₀>0, the centered stationary measure Z=σ−d ds has

    (1/L) E ∫_{I²}K(s−t)dZ(s)dZ(t) → 0.                             (3)

Every smooth real Schwartz function ψ with compactly supported Fourier transform satisfies K−c(ψ*ψ̃) positive definite for some c>0. Here ψ̃(x)=ψ(−x). This follows by choosing c such that c|ψ̂|²≤K̂ on the compact Fourier support, using the strictly positive continuous K̂ there. Hence the quantity before division by L in (3) bounds c E‖(1_I Z)*ψ‖²₂ from below. Uniform local mass of |Z| and rapid decay of ψ imply that the latter, after division by L, has lower limit at least c E|(Z*ψ)(0)|². Explicitly on the interior of I a distance ≥T from its boundary the error in replacing the truncated convolution by the full one is bounded uniformly by the tail sum of suprema of |ψ| on unit intervals beyond T. Integrate over this interior, use stationarity, then let T→∞. Thus Z*ψ=0 almost surely at zero, and translation invariance plus continuity gives identically zero almost surely. A countable family with ψ̂=1 on successively larger frequency intervals shows Z=0 as a distribution almost surely.

It would follow that μ(dx)=d x^(−2/3)dx on x>0 almost surely. This violates (1): take x,y in [R,2R] and z within 1/2 of x+y, with R=4ʲ. Each disjoint parameter block has volume comparable to R² and product density bounded below by a positive multiple of d³R^(−2). The sum over j diverges. This contradiction proves strictness. The strict gap is uniform: if moving weighted physical means over varying rows approached d₀, that single sequence of windows would have a stationary limit of intensity exactly d₀ by compactness and the bounded shell estimate. This is the forbidden equality case.

## Conversion to counting and rank averages

Partial summation gives

    ∫_X^Y A(x)x^(−1/3) dx/x = 3 Σ_{X<a≤Y} a^(−1/3)
                                  +3A(X)X^(−1/3)−3A(Y)Y^(−1/3).

The boundary is uniformly bounded for X≥1 by the elementary B₃ count. This gives the asserted counting density. For rank averages fix any K>0. Triple packing gives aᵢ≥c i³ uniformly beyond the first few ranks. All terms with pᵢ≤K and M≤i<N lie in the physical window [max(1,cM³),KN³], whose log width is 3log(N/M)+O_K(1). The identity pᵢ^(−1/3)/i=aᵢ^(−1/3) and the weighted physical estimate bound their normalized sum by 3(d₀−η′) in the limit. Terms with pᵢ>K contribute at most K^(−1/3)(1+o(1)). Let K→∞ and set η=3η′. Initial exceptional ranks cost o(1) and a single zero entry is omitted. This proves the negative-order conclusion.
