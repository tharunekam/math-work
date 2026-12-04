# Equal sparse Gaussian lattice masks

Let A and B each contain n=δT² points in an independently translated copy of the same T-by-T Gaussian integer grid, with T an integer. There is an absolute constant K such that, along every sequence with δ→0 and δ≥K/log T, some pin in B determines at least

    c n √(log W / log T) · exp(−(log 2+o(1)) H/log H)

different distances to A, where H=log(1/δ), W=C/δ, and C is a sufficiently large absolute constant. The same statement holds with colors reversed. In particular one can replace the square-root factor by 1/√log T. All logarithms are natural.

## Affine integer differences

Choose a pin in B. If every circle about it contains at most two points of A, it determines at least n/2 distances. Otherwise choose three equidistant A points. In A's lattice coordinates their two perpendicular-bisector equations have integer coefficients O(T), right sides O(T²), and nonzero integral determinant. Cramer's rule gives the chosen pin coordinates with common denominator O(T²) and numerators O(T³). Subtracting its bounded B-grid index writes the relative translation as a Gaussian rational with the same size bounds. After dividing numerator and denominator by their Gaussian gcd, the indexed differences have the form w=d+g(x−y) with coprime d,g in Z[i], g≠0 and |w|=O(T³). Physical distances are |w|/|g|. For fixed y the indexed x map injectively to w, so no more than r₂(m) points in A have Nw=m.

## A cutoff of density 1−O(δ)

Set X=H/(log H)³, z=H/(log H)⁵ and J_p=3+ceil(H/log p) at each split rational prime p≤W. The estimates below concern sufficiently large H, so z>1 and X>2z. Use the scalar period R=∏_{p≤W, split}p^(J_p) and write u_λ=min(v_λ(w),J_p) for both Gaussian primes λ dividing p, including u_λ=J_p when w=0. Each λ dividing g has u_λ=0 identically. Every other λ has precisely the law of a geometric variable truncated at J_p under uniform residues of x−y modulo R. Its tails for 1≤h≤J_p are p^(−h). These variables are independent across the active Gaussian primes by the Chinese remainder theorem, since the affine map is invertible separately at every active prime power.

First discard residues having some u_λ=J_p. Their fraction is at most 2e^(−H)Σ_{p split}p^(−3)<δ/20. Indeed the sum is bounded by 1/125+∑_{m≥9}m^(−3)≤1/125+1/128. Next let S be the sum of u_λ above the primes X<p≤W. The one-variable moment bound for p>2z is

    E[z^u_λ] ≤ (1−1/p)/(1−z/p) ≤ exp(2z/p).

Consequently log E[z^S]≤C₁ z(1+loglog W)=o(H), for an absolute C₁. Choose

    k=ceil((H+C₁ z(1+loglog W)+log 20)/log z).

Markov's inequality gives P(S>k)≤δ/20. Since log z=log H−5loglog H, this k is (1+o(1))H/log H. Let L be the indicator of passing both cuts. Thus P(L=0)≤δ/10. Whenever L=1, all actual valuations in the sum equal their truncated values. In particular w≠0: w=0 would require g a unit by coprimality, and would fail the first cut.

On L=1 the small-prime part of the representation count obeys

    Σ_{p≤W, split} log(1+v_p(Nw))
       ≤ X log(1+2 max_{p≤X} J_p) + k log 2
       ≤ (log 2+o(1)) H/log H.

The first term is O(H/(log H)²), and log(1+j)≤j log 2 handles the other primes. The cutoff was imposed on the sum of the two Gaussian valuations above each rational prime through the formula v_p(Nw)=v_π(w)+v_π̄(w).

## Actual pairs and distances

Chebyshev's prime-count bounds give log R≤4ϑ(W)+Hπ(W)=O(W), since log W=H+O(1). Fix C in W=C/δ as described below, then choose K sufficiently large in δ≥K/log T. This ensures R≤T^0.1. Each residue class of an indexed lattice box modulo R contains at most (T/R+1)² points. For every fixed pin y the number of x∈A failing L(x−y) is at most (1+R/T)² T² δ/10 ≤ n/5 for T large. Hence Σ_{A,B}L(x−y)≥4n²/5, uniformly over both masks, with no equidistribution assumption on either one.

Apply the high-prime block minorant and two-dimensional large-sieve estimate from the independent derivation in blob 32fa76146eb6661941dd0643ab0e7d14b6e99a56. For clarity, its input and conclusion here are as follows. For W<p≤Y=T^η, choose exponents 1 or 2 at each split Gaussian prime. Write F for the exact indicator of surviving these divisibilities in w and V for its uniform mean. The signed minorant for F has mean ≥V/2, all its nontrivial Fourier coefficients are O(V/W), and every frequency denominator is ≤T^0.25. The local bad-event means for affine w remain ≤2/p, including when g makes some primes inactive. Multiply the minorant by L≥0. The terms with no high-prime frequency sum to at least (V/2)ΣL. Absolute values of all Fourier coefficients of L are ≤1. Distinct frequencies of the remaining product have denominators ≤R T^0.25≤T^0.35 and hence are separated by ≥T^(−0.7) in torus sup norm. The large sieve bounds their total contribution in absolute value by C₂(V/W)T²n, independently of the mask and exponent choices. Take C large enough that C₂/(Wδ)≤1/10. It follows that Σ_{A,B}LF≥c Vn².

Average over independent equiprobable exponent choices. At a Gaussian valuation v the expected survival is 1, 1/2, 0 for v=0,1,≥2, respectively, so it is at most 2^(−v). For split p>Y the total v_p(Nw) is O(1/η) by the polynomial bound on Nw. The exact representation count r₂(Nw)=4∏_{p split}(1+v_p(Nw)) thus gives

    Σ_{a,b:w≠0} 1/r₂(Nw)
       ≥ c n² E[V] exp(−(log 2+o(1)) H/log H).

Each inactive prime only raises the mean V. Hence E[V] is at least the product over W<p≤Y, p≡1 mod 4, of (1−1/(2p)−1/(2p²))², which is ≫√(log W/log T) by Mertens' formula in the progression. Divide the pair sum by n and use the pinned representation-count bound in the first section. This proves the stated lower bound for the actual distance palette. The constants in the cutoffs and sieve are absolute, and the o(1) in the exponent tends to zero with δ.

This local obstruction applies to the moderately sparse translated Gaussian grids specified above. The balanced unrestricted planar problem remains open.
