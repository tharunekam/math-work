# Explicit lower-Dini transfer and a scale-averaged identity

For the ordinary Euler ratio CDF F, at every interior point,

liminf_{h↓0} [F(x)−F(x−h)]/h ≥ (13/43) liminf_{h↓0} [F(x+h)−F(x)]/h.

This compares the two lower Dini derivatives in the extended nonnegative reals. It removes the existence and finiteness hypothesis in the 13/43 transfer for an actual one-sided derivative. The stronger multi-prime constant previously obtained for an actual finite right derivative is a different result. The question of an ordinary positive finite derivative remains open.

Use the log-coordinate law μ, center y, cumulative mass R(t), events E and scale H=1/h from lower-dini-directional-comparison.md. Set α=30/43 and ℓ=log H. If the output lower derivative is infinite the result is immediate. Otherwise choose h↓0 with μ(E)/h tending to its finite lower limit M.

## Logarithmic distribution of the input mass

For each fixed α<γ<1 the quantity J(h^γ) from the adaptive argument is bounded along this sequence by a constant depending only on γ and 1+M. Indeed choose α<a₂<a₁<γ and repeat that proof with these endpoints; the essential short-interval margin is 2−1/a₂>17/30. If J(h^γ)≤1 the assertion holds directly. Otherwise start the 4-adic argument from J(h^a₁)≥1. It supplies v≥h^a₁ with J(4v)≤K J(v), where K depends only on the endpoints, and μ(E)/h≫_γ J(v)≥J(h^γ).

Push the measure dR(t)/(tℓ) on t∈(h,h^α) to the exponent variable s=log(1/t)/ℓ; denote it by ρ_h. These measures have bounded mass on every compact subinterval of (α,1) by the bound on J. Pass to a vaguely convergent subsequence ρ_h→ρ. For a nonnegative C¹ test f compactly supported in (α,1), integration by parts and t=H^(−s) give

∫ f dρ_h = ∫ [f(s)+f′(s)/ℓ] R(h^s)/h^s ds.

For any compact [a,b]⊂(α,1), ∫_a^b R(h^s)/h^s ds is bounded along the sequence. Fubini bounds it by R(h^b)/(h^b ℓ)+∫_[h^b,h^a] dR(t)/(tℓ), which is O(J(h^γ)) with any α<γ<a. The f′ term therefore tends to zero. If m is any finite nonnegative number strictly below the lower input slope, R(h^s)/h^s≥m for all s in the support of f and small h. Consequently ρ≥m ds. This step also rules out an infinite input lower slope if M is finite.

## A factorial-moment kernel depending only on residual exponent

Fix continuity endpoints α<a<b<1 of ρ. Let N count the selected primes H^a≤p≤H^b. We claim for each fixed k≥1,

E[(N)_k 1_E]/h → ∫_[a,b] k [log(b/s)]^(k−1) dρ(s)/s.

First use the free-bit kernel, summing over all ordered k-tuples with odds o_p=1/(p−1), requiring Y+Σ w(p_i)∈[y,y+h]. Given t=y−Y, all contributions have t between H^(−b)(1+o(1)) and k H^(−a)(1+o(1)). Choose a largest jump. Then w(p)≍_k t and its admissible values occupy an interval of length at most h. At fixed other positions its sum of prime odds is O_k(h/(tℓ)) by the inverse-prime estimate in lower-dini-directional-comparison.md. All other positions have bounded total odds. Thus the kernel is uniformly O_k(h/(tℓ)); constants may depend on the two fixed endpoints.

On the exponent core a+δ≤s≤b−δ, choose 0<ε<δ/2. Require the other k−1 primes to have exponents at least s+ε. Their jumps have sum o(t) uniformly. The distinguished prime with jump in [t−Σ w_i,t−Σ w_i+h] then has exponent s+o(1), falls strictly in the band, and contributes (1+o(1))h/(t sℓ). This follows from the uniform short-interval PNT, w′(p)=−1/[p(p−1)], and p=(1+o(1))/t. The other tuple weights sum to [log(b/(s+ε))+o(1)]^(k−1), uniformly by Mertens' theorem. There are k choices for the unique distinguished position. In any uncounted tuple, after choosing a largest jump of exponent s+O_k(1/ℓ), another prime must have exponent in [s−O_k(1/ℓ),s+ε]; the total odds of this additional position are O(ε)+o(1). The same largest-jump upper bound gives a total error O_k(ε+o(1))h/(tℓ). For k=1 there is no such error. Hence on the core the normalized kernel tℓ/h equals k[log(b/s)]^(k−1)/s up to O_k(ε)+o(1).

Removing repeated indices and requiring deleted bits absent preserves the limit. A repeated or reinserted index costs an extra odds factor O(H^(−a)). The remaining freely sampled kernel has at most k positive integer coefficients at most k+1 on its jumps. A largest jump is still ≍_k t, with its inverse interval of length at most h. Its total contribution integrated against μ is O_k(h) by the local bound on ρ_h, including the slightly enlarged exponent interval. A union bound over the finitely many positions gives an error o(h). The final kernel estimate outside the core is bounded, and its support enlarges [a,b] by O_k(1/ℓ). Weak convergence and endpoint continuity let its boundary contribution vanish on sending δ↓0. Integrating the core estimate against ρ_h, with ε↓0, proves the factorial-moment formula.

## Occupied bands

Bonferroni bounds 1_{N≥1} by finite alternating sums of (N)_k/k! from k=1 onward. Using the factorial-moment limits and then letting the truncation orders grow gives

Pr(E,N≥1)/h → ∫_[a,b] [exp(−log(b/s))/s] dρ(s) = ρ([a,b])/b.

Indeed the exponential series is uniformly absolutely convergent in s∈[a,b]. Since μ(E)/h→M, we obtain M≥ρ([a,b])/b≥m(1−a/b). Take continuity endpoints a↓30/43 and b↑1 and then m up to the right lower slope. The log-coordinate change gives the displayed result. The stronger intermediary M≥ρ([a,b])/b controls every limit of the right-hand logarithmic profile along a left-liminf sequence, even if the right derivative oscillates.
