# Linear prime-support bounds for affine images of multiplicative progressions

This strengthens the dense multiplicative-box proof in `../construction/multiplicative-boxes.md` by allowing an arbitrary rational translation and either sign of the dilation.

**Theorem.** Fix a positive integer d and C≥1. Consider n distinct positive integers x_e parameterized by different selected cells e of a d-dimensional integer box of side lengths L_i and volume V≤Cn, with

    x_e = T + λ Q(e),      Q(e)=∏_i r_i^{e_i},      0≤e_i<L_i,

where T,λ are rational, λ≠0 and the r_i are positive rationals. For all sufficiently large n, their off-diagonal pair sums have at least c_{d,C} n distinct prime divisors, uniformly in T, λ and the generators. Only the selected cells must represent different numbers. Values outside the selected subset may coincide or fail to be positive integers.

**Corollary.** For each fixed K, if A is a sufficiently large set of n positive integers, and there exists any rational T for which (A−T)(A−T) has at most Kn elements, then A has at least c_K n distinct primes in its restricted pair sums. Indeed discard a possible zero and take a sign class of size at least (n−1)/2. Its absolute differences from T form a subset B⊂Q_{>0} with |BB|=O_K(|B|). The Freiman–Green–Ruzsa theorem in the torsion-free abelian group Q_{>0} encloses B in a proper multiplicative progression of bounded dimension and volume ratio. Apply the theorem to the corresponding positive integers in A. Thus along any hypothetical little-o-witness sequence even the infimum over all rational translates of the multiplicative doubling ratio tends to infinity.

## Height mass after a rational shift

For contradiction take a sequence with k=o(n) supporting primes. By passing to a subsequence and restricting to a largest slice along every bounded side length, we may suppose all remaining side lengths tend to infinity. More explicitly, each L_i along a common subsequence is either bounded or tends to infinity. If the product of the bounded lengths is B≤B₀, a largest slice has n'≥n/B points, remaining box volume V/B≤Cn' and support ≤k=o(n'). Its new λ absorbs the fixed coordinates. At least one coordinate remains. After relabeling, choose x_*=max A. If x_*+T=0, delete this vertex and choose the new maximum as anchor. Now x_*+T≠0, k=o(n), and V≤2Cn after this deletion for sufficiently large n. Relabel C if necessary.

Write T=A₀/D in lowest terms with D≥1, and denote the sign of λ by σ∈{1,−1}. For each selected cell set

    z_e=D|x_e−T|=D|λ|Q(e)∈Z_{>0},       U=D(x_*+T)∈Z\{0}.

All z_e≡−σA₀ modulo D, so they are coprime to D. Put S=Σ_i L_i h(r_i), where h(u/v)=log max(u,v) for positive reduced rationals. The dimension is fixed; at least one varying generator differs from 1 on each box, hence S≥(min_i L_i)log 2→∞. Define w_e=z_e/|U| and choose the anchor cell e_* as reference, with τ=h(w_{e_*}). The inequalities h(xy)≤h(x)+h(y), h(x^{-1})=h(x) and h(x^m)=|m|h(x) give

    τ−S ≤ h(w_e) ≤ τ+S.

For each coordinate i, on a fiber with m selected positions t₁<…<t_m, the height triangle inequality gives

    (m−1) Σ_{e on fiber}h(w_e) ≥ h(r_i) Σ_{j<l}(t_l−t_j) ≥ (m³−m) h(r_i)/6.

Summing over fibers as in the underlying multiplicative-box proof and taking a coordinate maximizing L_i h(r_i) yields Σ_e h(w_e)≥c₀ nS for c₀=1/(12Cd) when n is large (every side is ≥2C). If τ≤2S this is at least (c₀/3)n(τ+S), while if τ>2S every h(w_e)>τ/2≥(τ+S)/3. Deleting the anchor term costs only τ≤τ+S. Hence for all large n

    Σ_{e≠e_*} h(w_e) ≥ c₁ n(τ+S)                                      (1)

for a positive constant c₁ depending only on d,C.

Fix a small constant 0<η<c₁/4. Partition the rescaled grid e_i/L_i into at most (2/η)^d cells of coordinate diameter at most η. As n tends to infinity, two distinct selected grid points e,f lie in one such patch. Write their reduced ratio z_e/z_f=Q(e−f)=u/v. Then u≠v, h(u/v)≤ηS, and D|u−v because z_e and z_f are congruent units modulo D. Moreover

    |u−v|=max(u,v) |x_e−x_f|/max(|x_e−T|,|x_f−T|).

When |T|≤2x_*, D≤|u−v|≤exp(ηS), so D(1+|T|/x_*)≤3exp(ηS). When |T|>2x_*, both |x_i−T| exceed |T|/2, while |x_e−x_f|≤x_*. The displayed identity gives D |T|/(2x_*)≤exp(ηS). As 1+|T|/x_*≤(3/2)|T|/x_* in this case, we have proved uniformly

    D(1+|T|/x_*) ≤ 3exp(ηS).                                          (2)

Let g_e=gcd(|U|,z_e) (in particular gcd(g_e,D)=1). Define

    L_e=(U+σ z_e)/(D g_e) = (x_*+x_e)/g_e ∈ Z_{>0}.

Indeed g_e divides U+σz_e=D(x_*+x_e) and is coprime to D. Thus L_e divides the genuine off-diagonal sum when e≠e_*. Since max(|U|,z_e)≤D(x_*+|T|) and x_*+x_e≥x_*,

    log L_e ≥ h(w_e) − log[D(1+|T|/x_*)] ≥ h(w_e)−ηS−log 3.

Also log L_e≤h(w_e)+log 2≤τ+S+log 2. Combining (1),(2) and S→∞ gives for large n

    Σ_{e≠e_*} log L_e ≥ (c₁/2) n (τ+S).                               (3)

## Prime-power counting

Fix 0<ε<1. If p^j divides L_e, it also divides (U+σz_e)/g_e, a signed sum of the coprime numerator and denominator of w_e. Therefore w_e is a p-adic unit congruent modulo p^j to the same sign −σ·sign(U) for every such e. This remains valid even if p divides some generator numerator or denominator, or divides D. Any two active cells have w_e/w_f=Q(e−f) congruent to 1 modulo p^j.

Write m_{p,j} for the number of active cells e≠e_* at a given prime power. Partition scaled coordinates into ≤(2/ε)^d patches. If m_{p,j}>0, a largest patch and differences from an active reference point in it give

    m_{p,j} ≤ (2/ε)^d [1+ Σ_{b∈W} 1_{p^j|D_b}],

where W is the set of nonzero integer offsets |b_i|≤εL_i with Q(b)≠1 and D_b is the positive absolute numerator-minus-denominator for Q(b) in lowest terms. All selected values are distinct, so each nonzero offset actually obtained has Q(b)≠1. Every D_b has log D_b≤h(Q(b))≤εS. Eventually |W|≤3^d ε^d V. The total log p-weight of the '1' terms before the prefactor is at most k(τ+S+log 2), by the individual upper bound on L_e. The total for each offset b is at most log D_b. We conclude

    Σ_{e≠e_*} log L_e ≤ (2/ε)^d k(τ+S+log 2) + 6^d ε V S.            (4)

Choose ε such that 6^d ε C≤c₁/8, with C the enclosing volume ratio after slicing and possible anchor deletion. As k=o(n), (4) contradicts (3) for large n. This proves the theorem.
