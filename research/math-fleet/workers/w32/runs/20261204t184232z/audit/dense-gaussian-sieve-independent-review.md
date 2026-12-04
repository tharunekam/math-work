# Independent check of the dense Gaussian-lattice sieve

## Scope

The conclusion follows for subsets A and B of axis-parallel side-T Gaussian lattice boxes, each with at least δT² points, for fixed δ>0 and sufficiently large T. Some pin in A determines at least c(δ)|B|/√log T different distances to B. Interchanging the colors gives the corresponding statement for a pin in B. The argument is an ordinary proof.

## Bonferroni coefficients

For a split prime p>W fix two exponents e,e′ in {1,2} and let E_p be the indicator of the union of the two Gaussian ideal divisibility conditions. Its normalized Haar mean g_p is at most 2/p, and every Fourier coefficient on the additive group modulo p² has absolute value at most g_p. In each block j with Σg_p≤H, put V_j=∏(1−g_p). Then V_j≥v>0 uniformly for W≥5. Write U_j for the inclusion-exclusion polynomial through the even degree 2r_j, T_j for its last unsigned elementary symmetric term, and F_j for the exact survival indicator. The inequalities U_j≥F_j≥0 and U_j−F_j≤T_j imply, by telescoping,
    
    ∏U_j − Σ_j T_j ∏_{i≠j}U_i ≤ ∏F_j.
    
This uses no positivity assumption on U_j−T_j. At zero frequency the relative difference between U_j and V_j, and the relative coefficient of T_j, are both bounded by ε_j=H^(2r_j)/((2r_j)!v). Taking r_j=r₀+j and r₀ sufficiently large gives Σε_j<1/2, so the global lower polynomial has mean at least (∏V_j)/2.

For a character supported on S_j≠∅ in block j, every surviving monomial must include S_j. Its coefficient in either U_j or T_j is ∏_{p∈S_j}Ê_p(χ_p) times a signed elementary-symmetric sum in the remaining g_p, of absolute value at most exp(H). This bound is independent of both r_j and the number of primes in a block. Divide out V_j≥v. In the product of U factors, trivial blocks then cost at most ∏(1+ε_j) uniformly. In the sum with one T factor, indices j outside the occupied blocks contribute at most a further Σε_j. The other indices contribute at most the number of occupied blocks. With t=Σ|S_j|≥1 and V=∏V_j the coefficient is therefore bounded by

    V(1+t) C^t ∏_{p∈S} (2/p) ≤ V (C′/W)^t ≤ C′V/W

for an absolute C′ and W≥C′. The constant remains independent of T and W.

## Spacing, cutoff and distance weights

Use scalar periods p² for the high-prime factors and an additional fixed period Q₀ for the small-prime cutoff L. They are pairwise coprime. The additive torus character of a product has a unique CRT decomposition, including when its local order is only p or the first component is trivial. Expansion of different monomials at a common character is already included in its block coefficient. The subsequent large-sieve sum uses each distinct frequency once. The scalar denominator in a high-frequency monomial is at most Y^[4Σ_j r_j2^(−j)], so choosing Y=T^η gives total denominator at most T^(1/3) after inclusion of fixed Q₀. Distinct such two-dimensional frequencies are separated in torus sup norm by at least T^(−2/3). The dimension-two large-sieve constant is O(T²): majorize the indicator of each support box by a constant times the product of two translated squared sinc functions dilated to scale 4T. Poisson summation makes all dual off-diagonal kernel values zero since the Fourier support has sup radius 1/(4T). The diagonal kernel is O(T²). Thus the high-frequency error is O(VT²√(|A||B|)/W) by Cauchy–Schwarz.

Take L to exclude both π^J and π̄^J for every split p≤W. L≥0, so multiplying the signed lower polynomial preserves its pointwise lower-bound property. All frequencies without a high-prime component must be retained together. Their contribution is exactly the mean of the lower polynomial times Σ_{a,b} L(a−b). For any a, each excluded translated ideal contributes O(T²/p^J+T/p^(J/2)+1) points in the ambient box of B, by covering with rotated Gaussian lattice cells. Choose fixed W large enough compared with 1/δ for the high-frequency estimate, then fixed J large enough to retain at least half the B points for every a. This gives the required ≫V|A||B| surviving pairs uniformly over exponent choices.

Under independent equiprobable exponents the mean survival at a Gaussian prime of valuation v is 1, 1/2, 0 for v=0,1,≥2, respectively. Thus the expected middle-prime survival is at most ∏2^(−v_p(Nz)). For z=a−b≠0 passing L, all small split-prime valuations v_p(Nz) are at most 2(J−1); the sum over p>Y is bounded when |z|≤T^O(1). The exact formula r₂(Nz)=4∏_{p split}(1+v_p(Nz)) gives 1/r₂(Nz) ≥ c L(z) E[F(z)]. Zero differences are removed by L. Averaging V gives ∏_{W<p≤Y, p split}(1−1/(2p)−1/(2p²))² ≍_W 1/√log Y by Mertens in the class 1 modulo 4. For a fixed pin the sum of inverse representation counts is bounded by the number of pinned distances, since at most r₂(m) opposite points have squared distance m.

Arbitrarily separated boxes also reduce to polynomial separation. Choose any a∈A. If each a-centered circle contains at most two B points, the full pinned palette already has at least |B|/2 entries. Otherwise take three B points on a common circle, translate the B box's lattice origin to zero, and solve their two perpendicular-bisector linear equations for a. The numerator coordinates are O(T³) and the nonzero determinant is integral, since the three circle points are noncollinear. Hence |a|=O(T³) and all cross differences have size O(T³), as needed.

## Vanishing density of the smaller color

Write α=|A|/T²≥δ>0, β=|B|/T²→0 and γ=√(αβ)≥(log T)^(−1+ε) with ε>0 fixed. Gaussian coordinates for a difference may have the form w=d+g(x−y), with g≠0, gcd(d,g)=1 and |w|≤T^C. In the preliminary reduction for translated grids, take a pin in smaller B and three equidistant points from larger A. Failure to find a triple at this pin gives |A|/2 distinct distances immediately. When the triple exists, integer perpendicular-bisector equations give the rational translation and polynomially bounded numerator and denominator. Reduction by their Gaussian gcd preserves the polynomial bound. All subsequent sieve inequalities count indexed lattice coordinates x,y before scaling.

Choose W₁=C/γ and W₀=C_δ(1+log(1/β)), with C and C_δ sufficiently large. Use the block lower polynomial above only for primes beyond W₁. For p≤W₀ use the indicator L₀ of the event that the sum of min(v_λ(w),J) over split λ above p is at most L, with L the ceiling of loglog W₀+(loglog W₀)^(2/3) and J=L+1. Each λ dividing g is inactive because λ does not divide d. At each other λ the affine map is a permutation modulo λ^J. Under uniform CRT residues, active truncated valuations are independent and have tails p^(−h) for 1≤h≤J. Their total mean is at most loglog W₀+O(1) by Mertens, and total variance is O(loglog W₀) since the second moment at one λ is O(1/p). Hence the small-prime bad-event probability is o(1), uniformly in the affine data. On passing L₀ every actual valuation equals its truncated value. This last conclusion uses J>L. When w=0, it is excluded by the small cutoff for W₀≥5. Indeed w=0 is possible only for a unit g, since g divides d.

For W₀<p≤W₁ let J_mid be the exact local survival product for the fixed exponent choices and let V_mid be its Haar mean. The total period Q of L₀ J_mid has log Q=O(J W₀+W₁)=o(log T). For a residue r modulo Q the normalized occupancy density a(r)=|A∩r|(Q/T)² is at most (1+O(Q/T))² and has mean α. The same upper bound holds for B. Fix the small component b₀ of a pin and write

    f(b_mid)=E_x a(x) L₀(x−b₀) J_mid(x−b_mid)/V_mid,

where the notation for L₀,J_mid includes the fixed affine offset. Averaging over independent uniform b_mid gives E f≥α−(1+o(1))P(L₀=0)≥α/2. For the p-th middle coordinate write k_p=(1−E_p)/(1−g_p). Its integral is 1. Two translates differ in normalized L¹ by at most 2g_p/(1−g_p)≤C₀/p. By positivity and the unit integral of the other normalized factors, changing one p-component of b_mid changes f by at most (1+o(1))C₀/p. McDiarmid then gives P(f<α/4)≤exp(−cδ² W₀)≤β/100 because Σ_{p>W₀}p^(−2)≤1/(W₀−1). The estimate holds for each b₀. Thus at most (1+o(1))βT²/100 actual B points are exceptional by the per-residue occupancy cap, irrespective of the internal structure of B. This proves Σ_{A,B}L₀J_mid≫|A||B|V_mid.

All coefficients of L₀ J_mid have absolute value at most E[L₀J_mid]≤V_mid, by pointwise nonnegativity. In the contribution with no high-prime frequency, retain the full preceding joint sum. In the other contribution the separated-frequency bound gives O(T²√(|A||B|) V_mid V_big /W₁), with a fixed absolute implied constant. Dividing by the main term shows relative error O(1/(γ W₁)). The choice of W₁ absorbs it. The lower bound is uniform in all exponent choices. Its expectation gains E[V_mid V_big] ≫ √(log W₀/log T); inactive Gaussian primes can only raise the product. The small-prime reciprocal-weight loss is at most 2^L. Dividing the pair sum by |B| produces a pin in B seeing

    ≫_δ |A|/√log T · (loglog(1/β))^(1/2−log 2+o(1))

distinct distances, in the stated density range. The exponent describes β→0. Fixed positive β has its own bound above.

The same period and spacing estimates also work down to γ≥K/log T for a sufficiently large fixed K. Chebyshev's bound gives log Q≤C₁W₁+O(JW₀)≤0.1 log T after fixing K; the second term is o(log T). Thus Q≤T^0.1, the total Fourier denominators are ≤T^0.35, and each residue cell has normalized capacity 1+o(1).
