# A sharp primitive multiplicity bound for weighted signed quadruples

Throughout, A is a finite integer B₃ set in [0,L]. All triples in the B₃ condition allow repetition. This note refines the uniform pair-cloud bound in `SeparatedFiveWitnessTangents.md`, using its signed quadruple decomposition. It gives a weighted finite cutoff inequality and a constant 2D at the quartic Fourier endpoint for every compact critical limit.

## Primitive representations of a displacement

Fix an integer d≠0. Call an ordered quadruple (a,b,c,e) primitive if a+b−c−e=d and {a,b} is disjoint from {c,e}. For a fixed value in the first coordinate there are at most two primitive ordered quadruples. Indeed, equality for two candidates gives b+c′+e′=b′+c+e. B₃ identifies the multisets. If b differed from b′ it would occur among c,e, contrary to primitivity. Thus b=b′, and the two unordered pairs {c,e} and {c′,e′}, with multiplicity, agree. Their two possible orders account for the bound. Swapping the positive slots, swapping the negative slots, and reversing the two pairs gives the identical bound with any one of the four coordinates fixed.

For four nonnegative weight functions w₁,w₂,w₃,w₄ on A, Hölder on the finite set of primitive representations gives

    Σprimitive w₁(a)w₂(b)w₃(c)w₄(e) ≤ 2 Πᵢ (Σₓ wᵢ(x)⁴)¹⁄⁴.                 (1)

Each fourth-power marginal in Hölder is bounded by twice its full sum. Thus the bound also holds after taking absolute values of complex coefficients.

For common nonnegative weights write M=Σw² and Q=Σw⁴. The nonprimitive quadruples at d≠0 must share a coordinate across the two pairs. One of four choices of the shared position can be made. The remaining entries satisfy u−v=d and this ordered pair is unique when it exists, because B₃ implies B₂ by padding with a fixed element. The total contribution at this d is at most 4M w(u)w(v). At displacement zero B₂ gives total weight at most 2M².

## A finite quartic estimate with the diagonal term explicit

Define F(t)=Σₐ w(a) exp(2π i ta/L) and Hₛ=∫(1−|t|/S)₊ |F(t)|⁴dt for S>0. The triangular frequency weight has integral S and nonnegative inverse Fourier kernel S sinc²(π S d/L), where sinc(y)=sin(y)/y. Expanding Hₛ by displacement, (1) bounds the primitive part by 8LQ, since

    Σ_{d≠0} sinc²(π S d/L) ≤ 2 Σ_{d≥1} min(1,(L/(Sd))²) ≤ 4L/S.

The final inequality integrates the decreasing function min(1,(L/(Sx))²) on x>0. The shared-coordinate contribution is bounded by 4M∫(1−|t|/S)₊|F(t)|²dt and hence by 4M√(S Hₛ). Including d=0 gives

    Hₛ ≤ 8LQ + 2SM² + 4M√(S Hₛ) ≤ 8LQ + 10SM² + Hₛ/2.

Taking S=2T yields the uniform bound, valid for every T>0,

    ∫₋ᵀᵀ |F(t)|⁴dt ≤ 32LQ + 80TM².                                      (2)

For complex weights take absolute values after expanding the triangularly weighted integral. Its inverse kernel is nonnegative. The derivation just given then applies to the common weight |w|. For probabilities uniform on n points (2) reads 32L/n³+80T/n². The second term becomes important at T of order L/n. It is also necessary for large T because the Fourier series is periodic.

One spatial consequence uses the cells and Cⱼ of `DyadicSpatialConcentration.md`. At scales 0≤j≤J use the same positive kernel. Hölder on each frequency band now bounds F's second moment there by the square root of the band length times the band's quartic energy. Sequence convolution with weights 2⁻⁽ʲ⁻ᵏ⁾⁄² gives

    Σⱼ₌₀ᴶ 2ʲ Cⱼ² ≤ 400 (32LQ + 80·2ᴶ⁻¹M²).                               (3)

The constant 400 follows from π²/2<5 and (1−2⁻¹⁄²)⁻¹<4, squared. The partitions may have independently chosen origins at every scale. In particular (3) controls the exponent 1/2 for all resolutions up to 2ᴶ≈L/n in the uniform case. For every level (2) also gives Cⱼ≲√(LQ) 2⁻ʲ⁄²+M, including finer resolutions.

## Compact critical limits and the quartic extension inequality

Let μ be any weak limit of normalized counting measures obtained as follows. Each of n vertices a∈[0,L] carries mass 1/n at position a/L, n→∞, and L≤Dn³. For bounded continuous functions f₁,…,f₄, apply (1) with wᵢ(a)=|fᵢ(a/L)|/n. At each lattice site d/L, the primitive signed quadruple measure has mass at most

    2 n⁻³ Πᵢ (n⁻¹ Σₐ |fᵢ(a/L)|⁴)¹⁄⁴.

Interval counts on a lattice of spacing 1/L now show that any weak limit of these primitive measures has an essentially bounded density with norm at most 2DΠᵢ‖fᵢ‖_{L⁴(μ)}. All nonprimitive terms disappear weakly, including d=0: shared cross coordinates have at most 4n³ ordered quadruples in total, and the diagonal at most 2n², against weights O(n⁻⁴). The actual finite signed quadruple measures converge to the fourfold convolution by weak convergence on compact support. Continuous approximation in L⁴(μ) gives the same density inequality for arbitrary fᵢ∈L⁴(μ). The identical bound holds for complex measures by total variation. Thus every such μ satisfies a four-linear spatial bound, including all mixed weights.

Write Eμ f(t)=∫ exp(2π i tx)f(x)dμ(x). Take the four factors to be fμ, fμ and their reflected conjugates. The Fourier transform of their signed convolution is |Eμ f|⁴. A positive Gaussian approximate identity at the origin gives, by monotone convergence on the Fourier side,

    ∫ℝ |Eμ f(t)|⁴dt ≤ 2D ∫ |f|⁴dμ.                                        (4)

For example one may use the Gaussian probability density with Fourier transform exp(−πεt²) and let ε decrease to zero. On the spatial side the integral against the fourfold density is bounded by its essential supremum. This proves (4) with the constant 2D directly.

The weighted sixth-moment identity in `DyadicSpatialConcentration.md` yields ∫|Eμ f|⁶≤6D(∫|f|²dμ)³ by the compact-limit argument. It applies to complex weights by Cauchy-Schwarz within each ordered sum and continuous approximation. Interpolating the sixth and quartic operator bounds gives, for 2≤p≤4, q=3p/(p−1) and 1/p=(1−θ)/2+θ/4,

    ‖Eμ f‖_{Lᑫ(ℝ)} ≤ (6D)^((1−θ)/6) (2D)^(θ/4) ‖f‖_{Lᵖ(μ)}.

In particular both the sum and difference convolutions of fμ and gμ have L² densities of norm at most (2D)¹⁄²‖f‖₄‖g‖₄ by Plancherel and Hölder. These estimates hold separately for every compact critical weak limit and require no averaging over scales.

The companion `PrimitiveQuarticMass.lean` converts four multiplicity-two marginal bounds into the weighted primitive inequality by an exact sum-of-squares identity and finite counting. `finite-packing/PrimitiveQuadFibres.lean` obtains all four bounds on actual quadruples from B₃ and proves the composed weighted inequality. The core Lean source in `finite-packing/PrimitiveQuadDegree.lean` states and proves the degree bound using the checked `PairWindowBudget.injective` lemma. A kernel receipt for this new source is pending. The accompanying exact-integer verifier checks each fixed-coordinate primitive degree, the weighted primitive marginal estimate and the shared-coordinate bound at every displacement of three explicit B₃ rows. The analytic inequalities are mathematical proofs in this note; this checkpoint has no Lean verification for them.
