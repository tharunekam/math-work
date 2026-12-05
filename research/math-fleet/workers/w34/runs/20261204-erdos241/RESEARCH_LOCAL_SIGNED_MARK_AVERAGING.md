# Local averaging of signed marks at scalar saturation

Worker w34, Erdős 241. This is a written conditional argument about integer B3 masks along a putative sequence at White's scalar upper value λ=2/c_*. It gives local averaging at arbitrarily slow diverging scales, including arbitrary sparse sets of shifts and up to two bounded, data-dependent label colors. It does not prove that such an extremal sequence is impossible.

Let A_j⊂[1,N_j] be B3, m_j=|A_j|, N_j→∞, m_j³/N_j→λ, and pass to a subsequence with spatial law μ_j⇒μ and stationary microscopic process law converging as in the earlier core notes. Write e(t)=exp(2πit). All circle integrals have mass one. The sole sixth-moment input below is the unweighted principal exhaustion from RESEARCH_PRINCIPAL_SIXTH_EXHAUSTION.md (blob 7470b2a8d3f4e1823b1c0a76d95e25684de2d9a7). No spatial approximation of a triangular array of colors in L² is assumed.

## Marked output and its profile

Choose any functions u_j,v_j,w_j:A_j→ℂ with moduli at most 1. At least one of the three is identically one. For a properly represented n=a+b−c, with a,b,c distinct and n outside A_j, set

    B_j(n) = [u_j(a)v_j(b)+u_j(b)v_j(a)] conjugate(w_j(c))/2.

Set B_j(n)=0 at all other integers. B3 makes the unordered positive pair and the negative label unique. B_j is supported in [−N_j,2N_j], with |B_j(n)|≤1. Write η_{j,u}=m_j⁻¹Σ_a u_j(a)δ_(a/N_j) and analogously for the other roles. Pass to a simultaneous weak-* subsequence of these measures, with limits η_u,η_v,η_w dominated in total variation by μ. The normalized marked output measures N_j⁻¹Σ B_j(n)δ_(n/N_j) tend weakly to

    ρ(s)ds = (λ/2) η_u * η_v * reflected(conjugate η_w).

Indeed the normalized full ordered triple tends to this convolution up to the factor 2. At most O(m_j²) ordered triples have a repeated label and their total contribution is negligible. The uniform integer mark bound implies |ρ|≤1 almost everywhere and ρ is supported in [−1,2]. Use the deterministic cell average D_j(n)=N_j∫_[n/N_j,(n+1)/N_j)ρ(s)ds. Set C_j=B_j−D_j and denote the circle polynomial of any finitely supported sequence L by L̂(θ)=Σ_n L(n)e(nθ).

## Uniform absolute continuity after removal of the macroscopic profile

For every sequence of measurable circle sets V_j of length tending to zero,

    N_j⁻¹∫_(V_j) |Ĉ_j(θ)|² dθ → 0.                                       (1)

First note the strength of principal exhaustion for the base unweighted F_j=Σ_a e(aθ). If X_j=|F_j|⁶/m_j³, then ∫X_j→6. On |θ|≤R/N_j the integral tends to λ∫_(|z|≤R)|μ̂(z)|⁶ dz. Bounded truncations of X_j on its complement converge in expectation to the corresponding truncations of |W(0)|⁶ because a vanishing-probability arc is removed. The exact unweighted sixth law is E|W(0)|⁶+λ∫|μ̂|⁶=6. Subtract truncations from the total, use x 1_(x>2K)≤2(x−K)_+, and let R,K tend to infinity. It follows that

    lim_(R→∞) limsup_j ∫_(V_j∖{|θ|≤R/N_j}) X_j dθ =0.                    (2)

For arbitrary bounded u_j the polynomial F_u=Σ_a u_j(a)e(aθ) satisfies ∫|F_u|⁶/m_j³≤6 by the B3 permutation count and the triangle inequality, uniformly in the chosen colors. Hölder with three exponents 3, together with (2) for the uncolored factor, proves the analogue of (2) for |F_u F_v conjugate(F_w)|²/m_j³. Subtract the diagonal contractions (Σ_a u_j(a)conjugate(w_j(a)))F_v and (Σ_a v_j(a)conjugate(w_j(a)))F_u. Their normalized squares on V_j are o(1) after dividing by m_j³, by the uniform sixth-moment bound for each one-color linear field and Hölder. In the remaining polynomial the coefficient at n∈A_j is −u_j(n)v_j(n)conjugate(w_j(n)), and the repeated-positive proper coefficient has modulus at most one at each of O(m_j²) positions. All other coefficients are exactly 2B_j(n). The squared L² approximation error after normalization by m_j³ is O(1/m_j). Thus (2) holds for |B̂_j|²/N_j.

For fixed R the weak convergence of the output and its compact support give uniform convergence of Ĉ_j(z/N_j)/N_j to zero on |z|≤R. Its squared contribution divided by N_j on this arc tends to zero. In addition lim_(R→∞) limsup_j N_j⁻¹∫_(|θ|>R/N_j)|D̂_j|²=0. To check this last statement first approximate ρ in L² by a compactly supported smooth function. Its cell averages have total variation bounded uniformly, so summation by parts bounds the squared tail divided by N_j by O(1/R). The approximation error is bounded by its continuum L² norm via cell Jensen and circle Parseval. These facts combined with (2) prove (1).

One may restrict marks and profiles to the interval core [1,N_j] or any fixed spatial interval with fixed endpoints. For example first multiply by a smooth spatial cutoff φ(n/N_j). Such multiplication preserves (1): Fourier convolution has a uniformly L¹-bounded kernel. More explicitly use the inverse Fourier integral φ(n/N_j)=∫φ̂(t)e(nt/N_j)dt, bound the convolution via Minkowski, and use (1) on the translated shrinking-measure sets V_j+t/N_j with dominated convergence in t. Approximation of an interval indicator costs O(δ) in normalized squared array norm for a transition width δ because B_j,D_j are uniformly bounded. Endpoints cause at most O(1/N_j) error.

## Every growing set of shifts averages out the residual

For any data-dependent finitely supported complex kernels κ_j on the integers satisfying sup_j||κ_j||₁<∞ and ||κ_j||₂→0,

    N_j⁻¹ ||C_j*κ_j||²_ℓ² →0.                                               (3)

Indeed κ̂_j is uniformly bounded, and outside a subset of circle measure at most ||κ_j||₂²/ε² it has magnitude at most ε. Apply (1) on that subset, Parseval and the uniform bound on ||C_j||²/N_j elsewhere, then let ε decrease. A uniform average on any growing number of distinct integers meets the hypotheses. In particular (3) applies to every integer window length tending to infinity, however slowly, and to averages over growing sparse shifts. The assertion concerns the mean square across integer output positions. It does not give pointwise averaging at a particular output or on a vanishing-density set of positions.

There are also at most O_ε(1) distinct shifts h along this sequence with |Σ_n C_j(n+h)conjugate(C_j(n))|>ε N_j. If an unbounded number existed on a subsequence, choose a uniform weight with oriented complex phases on those shifts to align the correlation sums. Equation (3) and Cauchy–Schwarz would contradict their average lower bound. The allowed finite set of exceptional shifts may move with j.

The uncolored factor in the proof has a mathematical role. If all three roles receive the same rapidly oscillating linear phase then the entire unweighted marked output is modulated by that phase, moving its principal packet away from the origin. A macroscopic profile alone need not remove that packet. The present argument needs no weighted principal-exhaustion theorem in an enlarged nonspatial label space.
