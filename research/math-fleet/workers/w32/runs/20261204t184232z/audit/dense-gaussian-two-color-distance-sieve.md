# Arbitrary dense Gaussian masks in a common square: a two-color lower bound

Erdos661 / w32. Ordinary proof, no Lean checker receipt and no novelty assertion. The point masks need not be periodic or contain any intervals. This is a uniform *two-color* result, not a pinned assertion for a single dense arbitrary mask.

## 1. Result and the pair weight

For every δ>0 there is c(δ)>0 such that, for T≥2 and arbitrary sets
    A,B⊂{0,…,T−1}²,       |A|,|B|≥δT²,
one has at least c(δ)T²/√log(2T) distinct distances between A and B. They may overlap or be disjoint. In particular no two balanced positive-density subsets of a common square Gaussian grid achieve the root little-o, even if their masks, periods, or combinatorial complexity grow unrestrictedly with the square. A common similarity and lattice translation do not affect the conclusion. A variant for two separately translated parallel grids appears in §8. The theorem does not treat arbitrary sparse point sets.

Write O=Z[i], N(z)=z z̄. Put a=|A|, b=|B|. Each positive integer radius-squared t has r₂(t)=4∏_(p≡1 mod4)(1+v_p(t)) vector representatives when representable. Each fixed difference vector has at most min(a,b) ordered pair representations. Consequently
    H=Σ_{x∈A,y∈B,x≠y} 1/r₂(N(x−y))
       ≤min(a,b)·#{distinct positive squared cross-distances}.
We prove H≫_δ ab/√log(2T). Squared and ordinary positive distances have the same cardinality.

## 2. A periodic large sieve for the point masks

Write e(t)=exp(2πit), S_A(θ)=Σ_{x∈A}e(θ·x), θ∈(R/Z)², and analogously S_B. If Θ is any finite set of distinct rational frequencies of common scalar denominators ≤T^(1/3) (each frequency has its own common denominator for its two coordinates), then
    Σ_{θ∈Θ}|S_A(θ)|² ≤ C T² a,       Σ_{θ∈Θ}|S_B(θ)|² ≤ C T² b.       (2.1)
The constant is absolute for all sufficiently large T. Indeed two distinct frequencies have at least one nonzero coordinate discrepancy, of distance ≥T^(−2/3) mod 1. Here is an elementary proof of the needed spacing form. There is a nonnegative summable weight w_T(k)=C₁ [sin(π k/(4T))/(π k/(4T))]² on integer k, with the value at zero understood by continuity, that is ≥1 on [0,T]. Its periodic Fourier series is supported at distance at most 1/(4T) from 0 and its value at 0 is O(T): this follows by Fourier transforming sinc-squared to a triangle and periodizing, or by the elementary Fejér-kernel Fourier coefficients of the periodic triangular function. For arbitrary complex c_θ, majorize the sum over grid points of |Σ c_θ e(θ·x)|² by the sum over Z² with majorant w_T(x₁)w_T(x₂). All off-diagonal frequencies vanish by spacing; the diagonal is O(T²)Σ|c_θ|². Finite Hilbert-space duality gives (2.1). Cauchy–Schwarz then bounds Σ_θ |S_A(θ) S_B(θ)| by C T²√(ab) on this entire set of frequencies, regardless of the number of moduli. The same proof works for translated supports of side T, since translating changes only the phases.

## 3. Random local tests, small fixed primes and a large cutoff

Choose a large integer W depending on δ at §6, and a large fixed integer J depending on W,δ. At the finitely many split p≤W fix the two Gaussian primes λ|p and let L(z) equal 1 if none of these λ^J divides z, and 0 otherwise. Its period divides an ordinary integer m₀=∏_(p≤W,split) p^J. In particular L(0)=0 for W≥5. For each x, each excluded condition removes at most
    T²/p^J + O(T+1)
possible y in the entire ambient square, by the elementary Gaussian ideal coset estimate (a rotated square lattice of mesh p^(J/2)). One can fix J so large that Σ_(p≤W,λ|p) p^(−J)<δ/8; then take T sufficiently large for the finitely many boundary errors to total <δT²/8. Thus, uniformly in A,B,
    Σ_{x,y}L(x−y)≥3ab/4.                                            (3.1)
For L(z)=1 the contribution to r₂(Nz) from p≤W is bounded by a constant depending only on W,J.

At W<p<Y=T^η split, for each of π,π̄ independently choose exponent t_λ=1 or 2 with probability 1/2. For the moment fix the choices. Use the local Boolean function E_p(z)=1 if π^tπ divides z or π̄^tπ̄ divides z, else 0 (e.g. π^tπ denotes π raised to its chosen exponent). This local function has ordinary period p² in both coordinates, and mean
    g_p=1−(1−p^(−tπ))(1−p^(−tπ̄))≤2/p,
by independence of the two Gaussian prime-ideal residue conditions. All local Fourier coefficients of E_p in absolute value are at most g_p since E_p≥0. Write F(z)=∏_p(1−E_p(z)), V=∏_p(1−g_p). There are no tests at nonsplit rational primes. Expectations over random t_λ are denoted by E_t. For z≠0 the probability of survival at a Gaussian prime equals 1,1/2,0 for valuations 0,1,≥2 respectively and hence is ≤2^(−v_λ(z)). The total valuation of split primes p≥Y of Nz≪T² is ≤log(Nz)/log Y=O(1/η). Therefore
    1/r₂(Nz) ≥ c_(W,J,η) L(z) E_t F(z),      z≠0.                  (3.2)
At z=0 the right side also vanishes because L(0)=0. It suffices to show Σ_{x,y}L(x−y)F(x−y)≳Vab for every deterministic test choice, then average V.

## 4. A Brun block minorant with controlled Fourier coefficients

Partition the primes W<p<Y into blocks B_j for j=0,1,… by
    Y^(2^(−j−1)) < p ≤ Y^(2^−j),
truncate at W and stop when the block is empty below W. Empty intermediate blocks do no harm. Each has Σ_{p∈B_j}g_p≤C₀ for an absolute C₀, independently of W,Y: the sum of 1/p between u and u² is bounded uniformly for u≥2 by Mertens, with partial endpoint blocks bounded by the same argument. Taking W≥5, log(1−g_p)≥−C g_p, so each V_j=∏_(p∈B_j)(1−g_p)≥v₀>0 absolutely.

Write e_h(E) for the h-th elementary symmetric sum of the Boolean functions in a block, e₀=1. Set r_j=r₀+j with r₀ a large absolute integer, and put
    U_j=Σ_{h=0}^{2r_j}(−1)^h e_h(E),    T_j=e_(2r_j)(E).
Pointwise Bonferroni gives 0≤F_j=∏(1−E_p)≤U_j, and U_j−T_j≤F_j. For the finite collection of blocks define
    W⁻=∏_j U_j − Σ_j T_j ∏_{i≠j}U_i.
Telescoping ∏U−∏F using nonnegative U,F and 0≤U_j−F_j≤T_j proves W⁻≤F pointwise. The minorant can be negative; multiplying by the nonnegative L preserves this inequality.

The torus of periods of W⁻ is the finite CRT product ∏_(W<p<Y)(Z/p²Z)², so each additive character has a unique list of local components χ_p. Let S={p:χ_p≠1} and t=|S|. Use normalized finite Fourier coefficients. At trivial block character, independence of distinct rational primes gives
    0≤Û_j(0)−V_j≤T̂_j(0)=e_(2r_j)(g_p:p∈B_j)
                              ≤ C₀^(2r_j)/(2r_j)! ≤ ε_j V_j.
Choose r₀ so Σ_j ε_j≤1/16, using V_j≥v₀. This gives
    Ŵ⁻(0)≥V[1−exp(Σ ε_j)Σ ε_j]≥V/2.                                (4.1)

For an active block with S_j=S∩B_j nonempty, each monomial contributing to a coefficient at χ_j must contain every p∈S_j. Factor out ∏_(p∈S_j) Ê_p(χ_p), of magnitude ≤∏_(p∈S_j)2/p. The remaining primes contribute elementary symmetric sums of their nonnegative means g_p. The sum of their absolute values over all possible degrees is ≤∏(1+g_p)≤exp(C₀), regardless of r_j or |S_j|. Thus the Fourier coefficient of either U_j or T_j is bounded by
    C₂ V_j ∏_(p∈S_j)2/p
for an absolute C₂. At an inactive block the sharper bounds 1+ε_j and ε_j relative to V_j hold for U_j and T_j. Multiplying across blocks, a T_j correction in an active block costs the same as a U_j there, so summing these costs at most the number of active blocks (≤t). Summing inactive T_j corrections costs only Σ ε_j. Absorbing (1+t), factors C₂ per active block, and fixed constants into C₃^t gives for t≥1
    |Ŵ⁻(χ)| ≤ V ∏_(p∈S) (C₃/p).
For W>2C₃ this implies |Ŵ⁻(χ)|≤C₃ V/W for every nontrivial χ. Crucially this is relative to V; an absolute O(1/W) would not be enough as T→∞.

Every monomial used has degree ≤2r_j in block j. Its ordinary scalar period divides a product of p² of size at most
    Y^B,    B=4 Σ_{j≥0}(r₀+j)2^(−j)<∞.
Therefore every nonzero Fourier coefficient is supported at a rational frequency of denominator ≤Y^B, even though the common period of the whole polynomial can be much larger. Fix the absolute η>0 sufficiently small that Y^B≤T^(1/4). The constants in (4.1) and the nontrivial-coefficient bound are independent of this choice and of δ.

## 5. Multiplying by the small-prime cutoff preserves the useful Fourier gap

Every Fourier coefficient of L on its fixed period has magnitude ≤1, since 0≤L≤1. Its frequencies have denominators dividing m₀ and are supported solely at p≤W. In L W⁻ each frequency has a unique decomposition θ=θ_small+θ_large into a small-period frequency and a character of the large-prime torus. This follows either from CRT or because the orders of the two character groups are coprime, so their intersection on (R/Z)² is trivial. Consequently the coefficient is exactly the product, without summing over aliases. A nonzero large component gives a coefficient of magnitude at most C₃ V/W. The frequencies with large component zero make up exactly the function Ŵ⁻(0)L(z). Every supported frequency has denominator ≤m₀ Y^B≤T^(1/3) for all sufficiently large T depending on the already fixed W,J.

Fourier inversion on the finite common period, followed by (2.1), now yields
    Σ_{x,y} L(x−y) W⁻(x−y)
       ≥ Ŵ⁻(0) Σ_{x,y}L(x−y) − C₄(V/W) T²√(ab).                    (5.1)
Indeed each nonzero-large contribution is bounded using its coefficient supremum and Cauchy–Schwarz over the ENTIRE separated frequency set, not by summing separate sieve errors over conductors. In particular no factor depending on the huge but fixed small-prime period is paid in the large sieve constant. Reality follows from the real functions, or bound the absolute error.

Take W>max(5,2C₃,16C₄/δ). Since √(ab)≥δT², (3.1), (4.1) and (5.1) give, for every test choice,
    Σ_{x,y} L(x−y)F(x−y) ≥ Σ L W⁻ ≥ V ab/4
after increasing an absolute constant in W if necessary. The order is important: all block constants are absolute, W now depends only on δ, J is chosen after W, and T is allowed to exceed a δ-dependent threshold. The small-prime cutoff removes only an arbitrarily small fixed proportion of pairs *before* the high-frequency error is estimated; there is no iteration of a progressively worse density bound.

## 6. Averaging the mean and finishing the count

Independence of the choices gives
    E_t V=∏_(W<p<Y,p≡1 mod4)(1−1/(2p)−1/(2p²))² ≫ 1/√log(2T)
with an absolute lower factor when δ is fixed (discarding p≤W only increases the product). Indeed the logarithm equals −Σ_(p<Y,p≡1 mod4)1/p+O(1) if the product includes all split p<Y, and that sum is (1/2)log log Y+O(1). This fixed-modulus Mertens fact follows by partial summation from the prime number theorem with fixed modulus 4; see e.g. the Siegel–Walfisz statement in §1.1 of W. Kai, https://arxiv.org/pdf/2209.11816v3 . Unlike a growing progression modulus, only this classical fixed-modulus prime distribution is required.

Average (5.1)'s consequence and apply (3.2). The preceding choice of constants proves H≫_δ ab/√log(2T) for T sufficiently large in terms of δ. Dividing by min(a,b) proves the asserted number of positive distances in the asymptotic range. For bounded T it suffices to count distances including zero and decrease c(δ), since nonempty colors always determine at least one value. No density is inferred from one pinned point: the use of the FULL pair count, with two additive Fourier transforms in (5.1), is essential.

## 7. Scope and contrast with the one-pin question

The two-color hypothesis cannot be replaced by one arbitrary dense color and one specified pin. For example use finitely many rational split primes and count how many divide a Gaussian norm. Their local divisibility probabilities are 2/p−1/p² under uniform lattice points and 1/p under uniform distinct represented integers, independently across the primes for both fixed finite distributions. The first mean is almost double the second, with variances bounded by the corresponding means. Put the threshold strictly between those means, e.g. 1.5Σ1/p. As the fixed prime family expands, the uniform-vector probability of exceeding the threshold tends to one while the distinct-integer probability tends to zero, by Chebyshev. Taking the spatial scale sufficiently large at each finite stage gives a density-tending-to-one grid mask with o(T²/√log T) distances to the origin. The fixed-progression statement for distinct represented integers is recorded in O. Gorodetsky, https://arxiv.org/pdf/2111.12662v4 §1A; for these divisibility events it already follows from Landau's law and the representability-preserving multiplication by split primes. This observation is compatible with (1): the second color here has one point. There are also near-balanced constructions with the smaller density tending to zero, documented separately.

## 8. Two independently translated grid windows on the same mesh

The same lower bound holds for arbitrary dense masks on two independently translated square grids with the same mesh, orientation and side T in grid units. There is NO restriction on the real translation separating their two windows. Make a common Euclidean similarity and subtract the first window's corner, so the sets are X⊂{0,…,T−1}² and τ+Y where Y⊂{0,…,T−1}². If every pinned circle about a chosen b∈τ+Y contains at most two points of X, it already gives ≥|X|/2 distances. Otherwise choose three points x_i∈X at equal distance from b. They are noncollinear, and Cramer's rule on
    2b·(x_i−x_1)=|x_i|²−|x_1|²,   i=2,3,
gives b=a/q with q a nonzero ordinary integer, |q|≪T² and a∈O, |a|≪T³. Subtracting the bounded integer index of b gives τ=a′/q with |a′|≪T³. After dividing q and −a′ by their Gaussian gcd, choose g,d∈O, g≠0, (d,g)=1, so that the numerator for the displacement is
    w=d+g(x−y),       w/g=x−(τ+y),       |w|≪T³ for all x∈X,y∈Y.
Thus there is no large-prime tail dependence on a possibly unbounded external translation. Equal physical distances correspond exactly to equal Nw; each w specifies x−y uniquely, giving again multiplicity ≤min(|X|,|Y|).

Run the entire preceding proof with functions of t=x−y testing w=d+gt. A congruence λ^j|d+gt is impossible if λ|g, and otherwise picks one coset modulo λ^j. At a fixed rational split p the two active prime-ideal conditions remain independent over uniform t mod p². Every g_p and |Ê_p| is bounded by 2/p exactly as before, and the averaged density product can only increase when inactive factors are omitted. The small-prime cutoff L(t) is nonnegative and its excluded classes are still at most the same fixed family of Gaussian cosets, so (3.1) remains uniform. If w=0 and g is coprime to d, the original singular pair need not be analyzed: L(t)=0 since every finite split small prime power divides 0 (in fact such an integral t requires g a unit). The additive frequencies are Fourier coefficients of the affine tests as functions of t, so the same denominator bound and the SAME large sieve on X,Y apply. Finally Nw≪T⁶ gives a large-prime exponent bound O(1/η) with a larger absolute constant. This proves the claimed uniform translated-window result. It does not treat two incommensurable mesh scales or arbitrary distinct rotations by this identical argument.

## Review status

This is a substantive ordinary proof for the specified dense lattice family. The ingredients distinct from the earlier pinned full-grid sieve are the explicit block minorant's V-relative Fourier bound, separation of rational frequencies, and temporal ordering of the finite valuation cutoff with the two-color estimate. Claim_audit independently checked the zero/nonzero block coefficients, finite-period frequency uniqueness, spacing, and signed-small-cutoff step; the parent independently checked the block sign and coefficient mechanism and the arbitrary-translation extension. It is not a Lean receipt or an unconditional solution to Erdos661.erdos_661.
