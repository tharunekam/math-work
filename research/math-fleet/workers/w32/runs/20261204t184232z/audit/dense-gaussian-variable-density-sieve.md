# Quantitative two-color Gaussian bound when only the larger density stays positive

Ordinary mathematical corollary of audit/dense-gaussian-two-color-distance-sieve.md (blob b324a486465ccd6ec621349a12708731ffaa2183). No new Lean verification and no Erdos661 root-solution claim. This quantifies a simultaneous, nonperiodic, mildly sparse regime not covered by a fixed-density asymptotic.

The sharp statement is (3) in Section 3: with one color of density bounded below and the other moderately sparse, the loss exponent log 2−1/2 is on log log of the inverse smaller density. Sections 1–2 first prove a weaker estimate with one cutoff. The last section gives a matching lower exponent for arbitrary such masks; the separate constructive upper requires selecting the masks, and equal leading constants are not asserted.

Let T→∞ and let masks in two parallel, common-mesh Gaussian squares of side T have sizes a=αT² and b=βT². The two boxes can have arbitrary independent real translations as in §8 of the source. Write ρ=max(α,β), γ=√(αβ). Suppose ρ≥δ>0 and for some fixed ε>0,
    γ→0,           γ ≥ (log T)^(−1+ε).
Then, uniformly over the choices of the masks and relative translations, the number k of distinct cross distances satisfies
    k ≥ [max(a,b)/√log T] · (log(1/γ))^(1/2−log 2+o(1)).              (1)
Here the notation permits a positive multiplicative constant depending only on δ,ε and the absolute constants of the sieve. In particular the explicit loss exponent relative to the larger grid benchmark is log 2−1/2≈0.19315 on log(1/γ). More explicitly the loss is no worse than a fixed constant times (log W)^(1/2−log 2) exp(−O((log log W)^(2/3))), where W=C/γ and C is a sufficiently large absolute constant. The constant can be absorbed in the exponent notation since γ→0. This first, single-cutoff proof does not close the gap with the construction whose loss scale is log log(1/β); Section 3 closes that exponent gap with a second cutoff.

## 1. Variable cutoff and truncated valuations

Use physical displacements w=d+g(x−y), (d,g)=1, |w|≪T³ from the source's common-mesh reduction. For literally one common square use d=0,g=1. If one pin already has at most two points per circle, k≥a/2 for a pin of the smaller color against the larger; to make this immediate bound relative to max(a,b), pick the pin in the smaller color and swap the normalization/translation if needed. Otherwise the three-point circumcenter gives the stated bound on w uniformly. Positive distance fibers are still bounded by min(a,b)r₂(Nw).

Keep the absolute block/Fourier constants from the source. Choose W=C/γ with C sufficiently large so C₄ T²√(ab)/W ≤ab/16 and W>2C₃. Set
    u=log log W,    L=ceil(u+u^(2/3)),    J=L+1.
For split p≤W and each Gaussian prime λ over p define V_λ=min(v_λ(w),J), with V_λ=J at w=0. Include the local indicator
    L_small(x−y)=1 if Σ_(p≤W,λ|p) V_λ ≤L, otherwise 0.
Its period as a function of x−y divides the rational integer R=∏_(p≤W,split) p^J. Here R=T^o(1), uniformly because log R≤CJW=O((log T)^(1−ε)loglog W)=o(log T) by Chebyshev's bounds for primes. In particular R T^(1/4)≤T^(1/3) eventually. The condition L_small=1 ensures no capped valuation is at J, so the *actual* total small-prime exponent sum is ≤L, not merely its truncation. For large W, L_small vanishes at zero displacement.

For uniform t mod R in O, at λ|g one has V_λ=0 identically by coprimality; otherwise d+g t is uniform modulo λ^J. Hence P(V_λ≥j)=p^(−j) for j=1,…,J. Different λ, including the two factors of a split p, are independent by Gaussian CRT. One has
    E V_λ ≤1/(p−1),     Var V_λ ≤ E V_λ² ≤ Σ_{j≥1}(2j−1)p^(−j) ≪1/p.
The fixed-mod-4 Mertens sum over split p gives for V=ΣV_λ
    E V ≤u+O(1),    Var V≪u+1.
These bounds remain uniform in d,g, since inactive factors only lower the sum of means and variances. By Chebyshev, P(V>L)=O(u^(−1/3))=o(1). For any fixed opposite endpoint, counting ALL potential endpoints in the side-T square has this same exceptional fraction up to O(R/T+(R/T)²)=o(1): each of the R² residue cosets has count T²/R²+O(T/R+1). This is uniform in the translate/sign of t. Fix endpoints on the SMALLER side, and bound bad endpoints on the larger side by this whole-square count; since the latter has density at least δ, we obtain
    Σ_(x∈A,y∈B) L_small(x−y) ≥(1−o_δ(1))ab.
Fixing the endpoints in the other order and dividing by a vanishing density would be unjustified.

## 2. Unchanged large-prime estimate

The explicit Bonferroni block minorant W⁻ for tests W<p<Y=T^η, η>0 an absolute constant, has zero Fourier coefficient ≥V_high/2 and all other normalized coefficients of magnitude ≤C₃ V_high/W (same definitions as the source). These constants do not grow with W. All frequencies have denominator ≤T^(1/4). The cutoff L_small is nonnegative, bounded by 1, with relatively prime period R using only p≤W. Unique frequency decomposition thus gives the identical two-dimensional large-sieve bound after multiplication by L_small; its total denominator is still ≤T^(1/3). It follows, uniformly for each choice of the high-prime tests, that
    Σ_(x,y) L_small(x−y) F_high(x−y) ≥ c ab V_high.
The fact that the cutoff's period varies no longer costs anything once the denominator and residue-count bounds above have been explicitly verified.

For L_small=1, the small-prime factor in r₂(Nw) is at most 2^L. Large split p≥Y cost at most 2^O(1/η) since 0<Nw≪T⁶. The random exponents 1/2 coin test for W<p<Y, i.e. choose exponent 1 or 2 with equal probabilities, has the same pointwise survival comparison and expected product
    E V_high ≥ ∏_(W<p<Y,p≡1 mod4)(1−1/(2p)−1/(2p²))²
               ≍ √(log W/log Y).
The Mertens two-endpoint comparison is uniform for 5≤W<Y and Y→∞, with absolute upper/lower factors; the inequality accommodates inactive high factors. Thus the reciprocal representation sum is ≫ab·2^(−L)√(log W/log T). Divide by min(a,b) for the radius values. Since 2^(−L)=(log W)^(−log2) exp(−O(u^(2/3))), this proves (1).

The single-cutoff argument above is a first estimate. Section 3 improves the logarithmic loss while retaining the same proof scope.

## 3. Sharpening to the log-log imbalance scale by a second cutoff

Assume that the larger density α≥δ and the smaller density β→0 (swap the colors if necessary). Under the above condition on γ=√(αβ), the stronger bound is
    k ≥ [max(a,b)/√log T] · (log log(1/β))^(1/2−log 2+o(1)).         (3)
The factor can be bounded explicitly from below by a fixed positive multiple of (log W₀)^(1/2−log2) exp(−O_δ(√(log log W₀+1))) for W₀=C_δ(1+log(1/β)). This gives the same leading exponent log 2−1/2 as the companion congruence-mask construction with positive larger density; it neither treats equal arbitrary plane sets nor asserts equal multiplicative constants. See audit/near-balanced-gaussian-norm-divisibility.md for a different construction whose larger density vanishes.

Choose W₁=C/γ as in §2 for the HIGH-frequency error. Set W₀=C_δ(1+log(1/β)) with C_δ sufficiently large for the concentration estimate below. Eventually 5<W₀<W₁<Y since β tends to zero. At the small primes p≤W₀ use the indicator L₀ of §1 with u=log log W₀ and now L=ceil(u+C′_δ√(u+1)), J=L+1. Chebyshev, the uniform mean ≤u+O(1), and variance O(u+1) give P(L₀=0)≤δ/8 on the product of all small residues. The constant C′_δ is fixed once. For W₀<p≤W₁ split, keep the SAME random π-or-π² exponent choices, but use the EXACT nonnegative product indicator
    B_mid(t)=∏_{W₀<p≤W₁} (1−E_p(t)),
as a function on the finite medium residue product; its mean V_mid=∏(1−g_p). At W₁<p<Y use the Fourier block minorant of the main note and denote its modeled mean by V_high. The common period R of L₀B_mid divides
    [∏_{p≤W₀,split}p^J]·[∏_{W₀<p≤W₁,split}p²].
Hence log R≪J W₀+W₁=o(log T) under the original γ≥(log T)^(−1+ε) assumption. The proof below only needs R≤T^(1/12) and R/T→0: it also applies under γ≥C*/log T for a sufficiently large absolute C*, for all sufficiently large T depending on δ. Indeed W₁=C/γ≤(C/C*)log T; from α≤1 one has β≥γ² and hence W₀=O_δ(loglog T) in this larger range. Choose C* sufficiently large relative to the absolute θ(x)≪x and large-sieve constants, so R T^(1/4)≤T^(1/3). Thus this endpoint does not require treating an exponentially growing modulus by an unjustified uniform prime-distribution theorem.

### 3a. Putting many actual pairs through the medium primes

Fix all medium exponent choices, including any inactive λ|g in the affine displacement w=d+g(x−y). On the joint finite coarse residue group G=G₀×G_mid, define
    a(s)=|G|·#{x∈A:x≡s mod R}/T².
Here |G|=R² if all the indicated scalar moduli are used. Then E_s a(s)=α. Every scalar residue coset in the side-T square contains at most (T/R+1)² points, so 0≤a(s)≤(1+R/T)²=1+o(1) for all s, including those discarded from A. For a pin residue b=(b₀,b_mid) in this group put
    f(b₀,b_mid)= E_{s∈G} a(s) L₀(s₀−b₀) B_mid(s_mid−b_mid)/V_mid.
Each local K_p=(1−E_p)/(1−g_p) is a nonnegative probability density relative to the uniform medium coordinate; B_mid/V_mid is their product. For every fixed b₀,
    E_{b_mid} f(b₀,b_mid) = E_s a(s)L₀(s₀−b₀)
                            ≥ α−||a||∞ P(L₀=0) ≥ 3α/4
eventually. No regularity of a(s) or independence between its coordinates is assumed.

Under an independent uniform random choice of the medium prime coordinates of b, changing only one rational p-coordinate changes f by at most C/p, absolute. To see this, bound a by its supremum, L₀ by 1, integrate all the OTHER local K's to one, and bound the remaining difference by the L¹ distance of two translates of K_p. The probability density of a uniform group conditioned outside a bad set of measure g_p has L¹ distance 2g_p from uniform; hence two translates differ by at most 4g_p≤8/p. This holds for arbitrary translated affine local tests and deterministic inactive factors. Since Σ_{p>W₀}p^(−2)≤C/W₀, the bounded-differences concentration inequality gives
    P_{b_mid}(f(b₀,b_mid)<α/4) ≤ exp(−c α² W₀) ≤ β/100
after choosing C_δ. For completeness, the concentration inequality follows by revealing independent coordinates one at a time: the conditional expectation martingale has each increment in an interval of length at most its coordinate change bound c_j, and the exponential moment estimate exp(t²c_j²/8) for a mean-zero bounded increment gives one-sided tail exp(−2h²/Σc_j²). This uses no independence between A and B; only the counting measure on test residues is a product.

This exceptional bound is uniform in b₀. Hence the fraction of all joint residues which are bad is ≤β/100. Each such residue contains at most (1+R/T)² T²/|G| possible actual pins of the larger ambient square, so fewer than βT²/50 actual possible pin points are bad. An arbitrary B of cardinal βT² therefore has at least (49/50)b good pins. By the exact definition of a(s), for each pin y,
    Σ_{x∈A} L₀(x−y)B_mid(x−y)=T² V_mid f(y mod R).
Consequently for every medium exponent choice
    Σ_{x∈A,y∈B} L₀(x−y)B_mid(x−y) ≥ c₁ ab V_mid.                    (4)
One must divide by the *mean* V_mid when defining f, and use the uniform whole-square cap on a(s). Counting the exceptional residues with an unscaled additive O(R/T) error would needlessly risk losing relative control when β is small; the per-cell upper bound gives the displayed multiplicative estimate directly.

### 3b. High-prime Fourier error and the resulting factor

The function H₀=L₀ B_mid is nonnegative; its mean is ≤V_mid. Hence every normalized coarse Fourier coefficient satisfies |Ĥ₀|≤V_mid. The coarse period uses p≤W₁ and the high minorant uses p>W₁, with rational frequency denominators ≤T^(1/4). The same unique CRT frequency decomposition and large sieve as in the main note yield
    Σ H₀ F_high ≥ Σ H₀ W⁻_high
      ≥ Ŵ⁻_high(0) Σ H₀ − C₂ (V_mid V_high/W₁) T²√(ab)
      ≥ c₃ ab V_mid V_high.
Indeed the constant C in W₁=C/γ can be chosen so large that the final error is smaller than half the main term from (4). All constants here are independent of β and the exponent choices. The numerator includes V_mid in BOTH main and error; dropping it from the error would give a weaker or invalid result.

For H₀=1 the small-prime total multiplicity costs at most 2^L, while the tail p≥Y remains bounded by the polynomial displacement estimate. Average independently over all middle and high test choices. At the random primes their expected joint mean is at least
    ∏_{W₀<p<Y,p≡1 mod4} (1−1/(2p)−1/(2p²))² ≍√(log W₀/log T).
Thus the total reciprocal shell sum is ≫ab 2^(−L)√(log W₀/log T); dividing by min(a,b) proves (3). The use of a whole-grid pin family in the concentration argument is indispensable. This lower bound is not a claim about a single pin, about arbitrary sparse sets in unrelated meshes, or about general finite configurations in R².

Review: the two-cutoff scheme is due to the parent; the finite probability normalization, bounded-difference constant, CRT separation, small-prime cap, and order of parameters have been independently rederived here. All arithmetic analytic inputs remain those of the preceding note.
