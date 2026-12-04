# Fourier zeros of Sidon sets and signed holes in cyclic groups

Worker w34 / Erdős 241. Written research result; not a Lean checker receipt. This extends the zero-free half-linear lower bound in RESEARCH_ODD_GROUP_SIGNED_HOLES.md. It removes both the zero-free and the odd-order hypotheses for cyclic groups. It does not change the leading constant or solve the original interval problem.

## Statements

Let G be a finite abelian group of order M, let e be its exponent, and put r=M/e (the index of a largest cyclic subgroup). Let A be a Sidon set of m elements in the ordered-difference sense: each nonzero g in G has at most one expression a−b with a,b in A. Write F(χ)=Σ_(a∈A)χ(a), and let z be the fraction of all characters at which F vanishes. If m≥1, then

    z ≤ r τ(M)²/m,                                                   (1)

where τ counts positive divisors. More precisely, a vanishing character of order q>1 has

    m ≤ (M/q) 2^(ω(q)−1),                                           (2)

where ω counts distinct prime factors. The latter inequality does not assume G is cyclic.

Now let G_j be arbitrary finite abelian groups, let A_j be B3 in G_j (repetitions allowed), m_j→∞, and let h_j count holes in A_j+A_j−A_j in the full group. Suppose the fraction z_j of Fourier zeros satisfies z_j log(m_j)→0 on every subsequence with h_j=O(m_j). A sufficient group-theoretic condition is

    r_j τ(M_j)² log(m_j) / m_j → 0

along all subsequences with h_j=O(m_j). Under the sparse-zero hypothesis,

    liminf h_j/m_j ≥ 1/2.                                            (3)

In particular this holds for **every sequence of finite cyclic groups**, regardless of parity or primality, and for finite abelian groups with r_j≤m_j^(1−δ) for a fixed δ>0. No restriction on Fourier zeros of A_j is assumed in these examples. The ambient scale is M_j≈m_j³/2 in the close case. An order-m_j additive correction does not yield a leading density improvement.

## A finite Galois trace bound

Fix a character χ of exact order q>1 with F(χ)=0, and identify its image with the powers of a primitive q-th root ζ. Write χ(g)=ζ^u(g), using the surjective residue homomorphism u:G→ℤ/q. Every conjugate F(tχ) vanishes for t a unit modulo q, by the cyclotomic Galois action. Average its squared magnitude over these units. With C_q(v)=φ(q)^(-1)Σ_(t unit mod q)ζ^(tv), real by conjugation symmetry, the result is

    0 = m + Σ_(a≠b) C_q(u(a−b)).

The homomorphism has exactly k=M/q elements in each fiber. All ordered differences a−b in the sum are distinct in G, so the total magnitude of its negative terms is at most k Σ_v max(−C_q(v),0).

For clarity that last sum equals 2^(ω(q)−1). At a prime power p^a, subtracting the sum over multiples of p from the full residue sum shows that C is 1 at zero, −1/(p−1) at the p−1 nonzero multiples of p^(a−1), and 0 elsewhere. Its sum is zero and its absolute sum is 2. The Chinese remainder theorem factors C across coprime prime powers (the unit factors from changing primitive roots permute residues), hence the absolute sum is 2^ω(q). The mean is zero for q>1, so half of this absolute sum is the negative mass. This proves (2).

For an order q allowed by (2), its kernel size k satisfies 1/k≤2^(ω(q)−1)/m≤τ(M)/m. By the finite abelian structure theorem the dual has a cyclic factor of order e and a complementary factor of size r. The number of characters killed by q is at most q r, so the fraction of characters of exact order q is at most r/k. There are at most τ(M) possible orders. Summing proves (1); for cyclic G the exact order count is φ(q). If desired, an upper bound K on the multiplicity of each nonzero ordered difference gives the same argument with an extra factor K in (1) and (2), provided the diagonal residue-zero pairs are handled in the displayed identity (all a≠b still contribute via their differences).

## Why a sparse zero set suffices for the hole argument

It suffices to consider sequences with 0≤h≤Cm. We will exclude h=0 for all sufficiently large m on such a sequence, without requiring odd order. The exact signed count gives M=(m³−m²+2m)/2+h. In particular M=O(m³); τ(M)=m^o(1) by the elementary divisor bound. For completeness, for each ε>0 and every prime p≥2^(1/ε), (a+1)≤2^a≤p^(ε a); the finitely many smaller primes contribute a constant depending on ε times their same ε-powers. This gives τ(M)≤C_ε M^ε. Thus (1) ensures z log m→0 under the stated condition on r, including r=1.

Use the Fourier notation and normalized nonprincipal averaging of the companion note. Put Q=|F|², W=transform of the hole indicator, and c=2m−2. The exact relation on nonprincipal characters is F(Q−c)+F(2χ)conj(F)=−2W, for a consistent choice of conjugation in the transform. The finite character identity is valid in even order as well; its signed-image proof counts repeated-positive fibers via the injective ordered-pair map (a,b)↦2a−b. Only the occurrence of the principal character as a double needs extra care.

Let E be the nonprincipal characters with 2χ=0. Their fraction among all characters is at most 1/|2G|≤1/m. Indeed the characters annihilating 2G are the M/|2G| characters of the quotient, and doubling is injective on A since a B3 set is B2. At χ in E, u=F(χ) is real and F(2χ)=m. The identity becomes

    u(u²−m+2)=−2W(χ).

It gives Q≤m+O(√m): this is immediate if |u|≤√m, and otherwise divide the cubic bound by |u|>√m, using h≤Cm. In particular all exceptional amplitudes are O(√m). At a nonprincipal amplitude maximum L outside E one has L²≤c+L+2h/L, since 2χ is still nonprincipal. If L≤√m this is sufficient; otherwise 2h/L=O(√m) and the same inequality gives L=O(√m). In the vacuous L=0 case nonprincipal Parseval weight would contradict M>m for large m. This establishes L=O(√m) globally.

Call a nonprincipal character ordinary if it is outside E. On ordinary low characters, Q≤m, the triangle inequality first yields |F|≤2h/(c−Q−L)=O(1), then

    |F|≤(1+O(m^(−1/2))) |W|/m.

On ordinary high characters, division by |F|>√m gives Q=2m+O(√m). The nonprincipal Q-mean is (Mm−m²)/(M−1)=m+O(1/m); ordinary low Q is O(1), and exceptional characters have proportion O(1/m) and Q=O(m). Hence the ordinary high fraction among ALL nonprincipal characters is f=1/2+O(m^(−1/2)). The ordinary low fraction is likewise 1/2+O(m^(−1/2)). If h=0 along a subsequence, every ordinary low frequency is an exact zero, contradicting z→0. Hence h≥1 eventually.

For ordinary high, ordinary low and exceptional characters let H_high,H_low,H_exc denote their contributions to M^(−1)Σ|W|²=h, with the principal contribution omitted. The mixed energy M^(−1)Σ Q|W|² counts a+h1=b+h2 and is ≥mh. Its principal term m²h²/M is O(h). The ordinary low term is O(h), and at E one has Q≤m+O(√m) as above, irrespective of the size of H_exc. Thus

    mh ≤ (2m+O(√m)) H_high + (m+O(√m)) H_exc + O(h),
    H_low ≤ (h−H_exc)/2 + O(h/√m) ≤ (1/2+O(m^(−1/2)))h.

The second line uses H_high≤h−H_low−H_exc. No small-energy assumption on the order-two characters was made.

Let z' be the NONPRINCIPAL zero fraction, z'=Mz/(M−1). Let l' be the nonzero ordinary low fraction among nonprincipal characters. As zeros in E need not be ordinary, one should not simply subtract all zeros from 1−f. By the bounds for the ordinary low fraction and the total zero fraction, l'=1/2+O(m^(−1/2)+z'). The root mean square of |W| on just the nonzero low slice is ≤(1+O(m^(−1/2)+z'))√h, by the last energy estimate and division by l'. On this slice W cannot vanish. Thus the geometric mean of |F| is at most (1+O(m^(−1/2)+z'))√h/m there and at most (1+O(m^(−1/2)))√(2m) on the high slice.

The product of all NONZERO nonprincipal amplitudes in absolute value is ≥1: convolution by 1_A restricts to the integral augmentation lattice, and after its zero roots are divided out, the remaining characteristic polynomial has a nonzero integer constant coefficient. The upper contribution of the nonzero exceptional terms to the normalized log is at most O((log m)/m) by their proportion and maximum amplitude; negative log contributions there can safely be discarded in an upper bound. Therefore

    0 ≤ f log(√(2m)) + l' log(√h/m) + o(1)
      = (1/4) log(2h/m) + o(1).

In the second line the exponent replacement costs O((m^(−1/2)+z')log m)=o(1), since 1≤h≤Cm. This establishes (3). No logarithm of a zero coefficient occurs.

## Consequence for the actual integer mask

Let A⊂ℤ be Sidon of diameter d, and let P(X)=Σ_(a∈A)X^(a−min A). An order-q root of unity zero of P necessarily satisfies

    m ≤ ceil((2d+1)/q) 2^(ω(q)−1).

Indeed the integer differences in [−d,d] in any residue class number at most the indicated ceiling, and every nonzero integer difference occurs at most once. The trace proof above applies directly. In particular, on the unshifted L-point roots-of-unity grid with L≥d, the fraction of exact zeros is ≤3τ(L)²/m for L≥1: each residue of a difference modulo L contains at most 3 different integer differences. One may apply the trace argument directly for each divisor of L even if L=d and two endpoints coincide modulo L; the original coefficient multiset is retained, and any additional off-diagonal differences congruent to zero contribute nonnegatively. Equivalently the factor bound ceil((2d+1)/q)≤3L/q for q|L suffices. If L is polynomially bounded in m this fraction is m^(−1+o(1)) or smaller. This is a bound for exact grid zeros only; it does not control arbitrary real zeros, off-circle roots or almost-zeros of a limiting random field.

Reference for the classical background: T. M. Apostol, “Arithmetical properties of generalized Ramanujan sums,” Pacific Journal of Mathematics 41 (1972), formula (3), https://msp.org/pjm/1972/41-2/pjm-v41-n2-p01-p.pdf . The prime-power and product calculations needed here were included explicitly. The finite counting argument and its use in the signed-hole estimates were independently reviewed in this worker session; no publication priority is asserted.
