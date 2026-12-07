# Direct common-probe transport for imperfect all-origin rows

This gives the marked local homomorphism directly from a quantitative condition on the true raw Fourier moments. It does not require a pre-existing exact Freiman core. For raw marginal m of mean α_h put zχ=|m̂(χ)|/α_h, S_j=Σχ zχ^j, and R=S₆ S₂₄/S₁₆². Take any family of positive ambient direction density d, with α_h≥α>0, relative all-origin balanced-eight defect ≤η≤2^−43, and R≤R₀ for every row, where R₀≥1. If R₀ grows at most polynomially in log(1/α), the rank, log reciprocal spectral threshold and logarithmic loss of the marked subfamily are all polynomial in log(1/α) for fixed η. All generating frequencies come from the true spectra of one common product of physical translates. The result allows genuine nonzero output defects, unrelated row supports and nonlinear local homomorphisms.

Normalize π=m/α_h and put V=π*ṽπ*ṽπ, W=π*V. Thus ‖V‖₂²=S₆ and ‖W‖₂²=S₈. For M independent a_i sampled from π, let K(x)=M^−1Σ_i V(x−a_i). The exact Hilbert variance is E‖K−W‖₂²=(S₆−S₈)/M, by expansion at each physical x and independence of distinct samples. Define

  ρ=η/(16√R₀),   k=ceil(log₄(2/ρ)),   λ=η/(64k√R₀),   M=ceil(256/λ²).

The probability that ‖K−W‖₂>λ√S₆ is at most 1/256. This is an estimate relative to the actual convolution, rather than an L∞ estimate for the original set.

Choose one common physical probe tuple U in the ambient group. As in 33191b5, put Y_h(x)=Π_i m_h(x+u_i) and T_h(x)=Y_h(x) times the indicator that (x+u_i) is a good empirical tuple. Averaging over uniform U gives E_U E_x Y_h=α_h^M and E_U E_x(Y_h−T_h)≤α_h^M/256. By discarding rows of too little raw mass or too high a relative loss, one fixed U has a surviving set of ambient direction density at least d α^M/2 with E Y_h≥α^M/4 and E T_h≥7E Y_h/8. For x,y in the support of T_h, the two empirical functions for these physical starts are exact translates of each other. Thus ‖Δ_{x−y}W‖₂≤2λ√S₆ for *every* such pair.

Normalize T to a probability density ν. Smoothing W by k independent differences with law ν*ṽν moves it by at most 2kλ√S₆ in L². This follows by comparing each translated W and telescoping the k convolutions, or averaging the k-step triangle inequality. Write W_s for the smoothed function, whose Fourier multiplier is |ν̂(χ)|^(2k). If |χ(d)−1|≤ρ for every χ with |ν̂(χ)|≥1/2, then Plancherel gives ‖Δ_d W_s‖₂≤max(ρ,2·4^−k)√S₈=ρ√S₈. The two unsmoothing errors imply

  ‖Δ_d W‖₂≤4kλ√S₆+ρ√S₈≤η√S₆/(8√R₀).

The genuine raw weighted endpoint defect J_d of a9c3626 therefore satisfies

  J_d/C ≤ 2√S₂₄/S₁₆ · ‖Δ_d W‖₂ ≤ η/4.

This is uniform on the inferred Bohr set and immediately supplies the required average weighted transport for the imperfect all-origin marked law. The min-endpoint and shared-center argument then gives a locally additive output function on a regular shrink, agreeing with the differences on at least an α_h/4 fraction of the actual marked distribution. It uses no origin-independent declaration of the marks.

Weighted Chang selects at most 128 log(1/E T) generators Λ_h in the relative half-spectrum of T whose signed span covers it. A Bohr radius ρ/max(1,|Λ_h|) controls that half-spectrum. The transfer to the *unfiltered* common-probe marginal gives |Ŷ_h(χ)|≥(E T)/2−(E Y−E T)≥α^M/16 for every chosen generator. The product Y_h retains the actual transverse positive-definite expansion in each physical sidelength. Consequently all the generators admit the joint weighted graph bound of 08174b70 with true threshold α^M/16. Unlike a merely existential per-row Bohr set, this construction identifies spectra with transverse additive structure. The remaining reconstruction across directions is separate from this local homomorphism.

One sufficient condition for the ratio is small eightfold *physical* support. If S=supp(m) satisfies |8S|≤Dα_h p, then S₁₆=‖π^{*8}‖₂²≥p/|8S|≥1/(Dα_h) by Cauchy–Schwarz on its support. Also S₆,S₂₄≤S₂≤1/α_h by the cap m≤1. Thus R≤D², so a family with polylogarithmic D satisfies the theorem with no flatness or previously available mark model. Failure of this route at R₀ in particular forces |8S|>√R₀ α_h p. No universal moment-ratio bound is claimed.

A proper physical two-digit box A={i+Nj:0≤i,j<L} with 12L<N and 12L(N+1)<p has eightfold support size at most 64|A|. Taking the true input set F_p²×A and selector xy·j gives genuine independent-origin rectangular marks h₁h₂j for each nondegenerate direction. Changing the selector at a single physical vertex creates genuinely disagreeing origins while affecting at most 4/p² of them at each z, hence an eight-arrangement defect at most 64/p². Such rows satisfy the new result when p is large even though a physical affine line can otherwise cover only O(1/L) of the structural digit graph. This selector example demonstrates the marked-row statement and is separate from the bounded-function realization at 99b7304a.

The integer replay evaluates the Hilbert sampling identity on 60 genuine rectangle marginals and 187,500 two-center comparisons, of which 150,000 have nonzero physical variation. It calculates R directly from exact interval convolution counts in three proper digit boxes: the values rounded down to six decimal places are 1.732010, 1.732715 and 1.732719. In the last field p=2^61−1, the original-vertex contamination is below the actual relative error threshold. The Lean components give the exact centered independent-sample moment and smoothing/error estimates. The complete native compilation, unrestricted imperfect-row case, and registered all-k theorem remain separate obligations.
