# Thirty-eight more ordinary windows: arbitrary sparse-run tails through 28R

We return to the original exceptional support T in @kamijyojapan's W403 reduction. Let R=min T, assume every exponent in [R,2R) belongs to T, and write W=Σ_{e∈T,e≥2R}e and n=|T|. There is no restriction on the ordinary size, shape, or height.

**Theorem.** Let s be one plus the number of exceptional runs needed up to 2084R (splitting at the finitely many window boundaries changes this by an absolute constant). A collision implies

    W ≥ C R² − O(R s^{2083}) − log₂((n+2)!),     C > 407.

Here C≈407.51940949 is the explicit exact rational in the companion receipt. In particular, T⊆[R,28R) with a fixed number of runs cannot collide for any sufficiently large R. The result even permits s=o(R^{1/2083}). The upper bound on physical area for that window is only (28²−4)R²/2+O(R)=390R²+O(R); its population is O(R). No restrictions are imposed on the choice, ordering or lengths of remote intervals. A different order bound yields a more useful run exponent at shorter spans:

| Upper endpoint βR | Maximum certified moment order P | Sufficient run condition |
|---:|---:|---|
|6R|29|s=o(R^{1/29})|
|8R|59|s=o(R^{1/59})|
|10R|107|s=o(R^{1/107})|
|12R|167|s=o(R^{1/167})|
|15R|347|s=o(R^{1/347})|
|20R|479|s=o(R^{1/479})|
|25R|1439|s=o(R^{1/1439})|
|28R|2083|s=o(R^{1/2083})|

**The full first window is not necessary.** The same 28R conclusion already follows when only the initial ⌈R/64⌉ exceptional positions are mandatory, with the rest of the first window arbitrary. A different shape-free consequence reaches 20R without requiring any full interval: it suffices that at least half the bits in each first ⌊R/p⌋ positions are marked, for the 38 listed p. Both statements have the same sufficiently-slow run-count condition. More generally, for every original first word let V_p be the sum of exceptional exponents in [R,R+⌊R/p⌋). The 38 new windows alone give a necessary remote area of Σ_p p²ρ_p V_p, up to O(R s^{2083}) and the logarithmic factorial, where ρ_p is the exact certified density in the receipt. This permits marks at arbitrary locations through and beyond the displayed windows.

The constants in O are not intended for practical finite search at these large orders. The sixth-window paper gives much stronger complexity dependence in its shorter range. This proof is asymptotic at a bounded span ratio; it does not claim all span ratios or a complete registered residual.

## A weighted denominator ledger

Put M=2^R, X=Σ_T 2^{e−R}, A=Σ_S 2^{e−R}. Write σ_j for spreading a bit at i to j i. After dividing the moment equality by M, the order-k terms are M^{k−1} times the elementary Newton polynomial k!e_k, with exceptional multiplier binom(k+2,2). The polynomial k!e_k in power sums has **integer** coefficients: the coefficient for cycle counts m_i is a sign times k!/∏i^{m_i}m_i!, the number of permutations of that cycle type. In particular, no factorial denominators enter the ledger.

At a finite weight w, freeze σ_j(A), j≥2, as independent power sums. The linear term has coefficient 1, so formal inversion solves for A mod M^w using only integer polynomial operations. In each coefficient the total weight of a monomial is its Newton order, assigning X weight 1 and each jth spread weight j. This follows inductively on the coefficient of the formal variable M, or by substituting the already solved lower powers into these homogeneous Newton polynomials. Write W_h for the hth actual ordinary R-bit word, at normalized offset (h−1)R. Since

    σ_j(A)=Σ_{h≥1} M^{j(h−1)} σ_j(W_h),

selecting word h inside a jth spread has total weight jh in the combined expansion. One only needs h≤w/j. It is essential here to keep the formal inverse polynomial for ordinary powers of A; no uncharged spreading or extraction is used for the linear first power. Exceptional spreads have the same generator bound with h=1 because X is an integer word with runs.

For precision, start with D₁=O₁=1. At every weight w, bound D_w by the least common multiple of all products of generators 2^{j O_h}−1 (j≥2,h≥1), with the total additive weight Σ jh≤w. We may take equality in this definition. Set O_w=ord_{D_w}(2), treating modulus 1 as period 1. For fixed w all numbers are finite. They need not be expanded.

Indeed an ordinary word of a previous weight h is piecewise periodic with periods dividing O_h and can be written using O_h-dependent constants times O(s^h) pieces/single digits. In a settled segment the spread of order j of that finite periodic interval is the difference of two endpoint powers with coefficient denominators dividing 2^{j O_h}−1 (sum the geometric progression). Its absolute coefficients are uniformly bounded. Every transient digit may be kept separately. Why the claimed piece count holds: in the integer expansion of weight w a product of factors coming from earlier words h has at most the product of their O(s^h) piece counts, with total h bounded by the additive weight. Thus there are O_w(s^w) rational dyadic atoms, all bounded in coefficient and denominator dividing D_w. Between successive distinct nonnegative integer anchors the forced binary stream agrees with the partial rational phase. For a cell at position j with denominator ≤D_w, subtract an initial transient O_w(1)+ceil(log₂(1+Σ_{k≤j}|c_k|2^{k−j})); all these transients together are O_w(s^w), since each coefficient contributes at most twice its magnitude across all cell starts. Then the bits repeat with period dividing O_w. Restricting to the appropriate R-bit word cannot increase the number of pieces. This proves the induction, including the first word 3X mod M, whose period bound is 1 with O(s) local carries. All suffix estimates below incur O_w(s^w) errors, so weighting by physical position in a fixed w-window costs O_w(R s^w).

## A prime order whose term can be isolated

Fix an odd prime p≥5. Suppose p∤O_{⌊p/2⌋}, and let e be an upper bound on v_p(D_p). In all weight-≤p monomials *other than* the direct pth spread, every generator has j<p, h≤⌊p/2⌋, and p∤j O_h. The condition for the single h applies to all smaller h since D_h divide successively. Consequently each prime ℓ dividing such a generator has p∤ord_ℓ(2). For ℓ≠p, a higher power of ℓ can multiply this order only by an ℓ-power, so still introduces no p in the period. Set b=v_p(2^{ord_p(2)}−1), d=max(0,e−b). There exists an integer H coprime to p such that p^d(2^H−1) annihilates all these old rational denominators: take an H divisible by every relevant ℓ-power order for ℓ≠p and by ord_p(2). Odd-prime binomial lifting gives v_p(2^H−1)≥b. Multiples of a suitable H can realize **any desired nonzero class modulo p** while retaining the annihilation.

The direct order-p term itself is exactly

    (p−1)![binom(p+2,2) σ_p(X)−σ_p(W₁)]

for odd p, by the coefficient of the pth power sum in Newton's identity. At position pR+j, j<R, only the initially prescribed full exceptional stream and its ordinary triple are seen by these pth spreads. Their signed tails at low digits are −1 and −3. After at most 2p initial bits both endpoint values have started. Modulo integers the direct rational class is a sign times

    M^{p−1} c_p/(2^p−1),      c_p=(p−1)! p(p+3)/2.

This uses σ_p(−1)=−1/(2^p−1) and σ_p(−3)=1−2^{2p}/(2^p−1). Every prime factor of 2^p−1 has multiplicative order p for 2 and is at least 2p+1, so no such factor divides c_p. The previous annihilator leaves a nonzero class of precisely period p. This is true for every partial phase in the rest of the word, not merely as an assertion about a final integer sum.

## How residue rotations force binary population

Let w(±m) be the number of signed dyadic summands in the nonadjacent binary expansion of m (this explicit representation suffices; minimality is not used). For a cyclic binary word V of length p, write r_p(V) for its number of 0→1 transitions, so either constant word has zero. The forced word in the pth window has settled density at least

    max_{1≤k<p} r_p((2^k−1)p^d c_p mod (2^p−1))
       / [2p · w(±p^d)].                                          (1)

To see this, represent any current settled rational phase of period dividing L by its cyclic L-bit numerator modulo 2^L−1; take L a common multiple of its period and p. Multiplication by a power of 2 rotates that numerator. Modulo 2^L−1, adding or subtracting a single rotated unit bit can increase the cyclic transition count by at most one: the carry or borrow traverses one constant run, changing only its two boundary transitions. The wrap and zero cases obey the same bound. Consequently applying an integer multiplier that is a sum of t signed unit shifts to a word of population a can produce at most ta cyclic runs. Apply the annihilator p^d(2^H−1), expressible as 2w(±p^d) signed shifts. Its output is a repetition of the indicated p-bit word, up to sign and rotation (which preserve transition count for a nonzero class). Choosing H≡k mod p yields at least (L/p)r_p such runs. This proves (1) independently of the size of L, including enormous joint periods.

Each surviving p thus pays (p+1/2) times its density in units R² from the disjoint physical interval [pR,(p+1)R), up to O_p(Rs^p); summing suffixes again handles the increasing weights. Start with the independently proved [SixthPhysicalWindow.md](SixthPhysicalWindow.md) area 299/40 through [5R,6R). Do not count p=5 a second time.

## Arbitrary low bits and the two stronger prefix tests

Fix j in the pth relative window. In the endpoint expansion for σ_p, the numerator modulo 2^p−1 of the partial spread is the negative of the current bit at ⌊j/p⌋, since all endpoint powers 2^{p b} equal 1 modulo that denominator. Thus the numerator of the isolated phase is, up to the common factorial, sign, and dyadic rotation, binom(p+2,2) x_{⌊j/p⌋}−y_{⌊j/p⌋}, where x is the first exceptional word and y=3x mod M. Wherever the two bits equal 1, the identical transition-count proof gives the same ρ_p as in (1). The cases with other bits need not be charged. The two first words differ in O(s) bit positions by the local tripling carry estimate. They also have physical area difference O(Rs). In the pth word this loses only O_p(Rs) area. Applying the suffix count to all full groups of p sites gives at least p²ρ_p V_p up to O_p(Rs^p). Summing over the finite 38 primes gives the claimed low-word inequality without the previous full-window contribution.

When the first ⌈R/64⌉ positions alone are required, the asymptotic lower area coefficient from each p is ρ_p[p q+q²/2], with q=min(1,p/64). Every other marked bit only strengthens the bound. The exact sum exceeds 391 (approximately 391.0853), already larger than 390. For the half-population assumption use V_p≥R·⌊R/p⌋/2 per window. The coefficient is Σ_p pρ_p/2=35923/180≈199.5722>198, whereas the possible remote area through 20R is at most 198R²+O(R). The executable verifies both inequalities by exact fraction arithmetic.

## Verifying eligibility without constructing enormous periods

For every tested prime ℓ≤2500 compute bounds U(w,ℓ)≥vℓ(O_w) and E(w,ℓ)≥vℓ(D_w). Start from weight 1 with zeros. For each weight k and factorization k=jh, j≥2, put I(j,h,ℓ)=vℓ(j)+U(h,ℓ). For odd ℓ, if every prime exponent in ord_ℓ(2) is covered by v_q(j)+U(h,q), bound the ℓ-valuation of 2^{j O_h}−1 by b_ℓ+I(j,h,ℓ), b_ℓ=vℓ(2^{ord_ℓ(2)}−1). Otherwise the valuation is zero. Take the maximum G(k,ℓ) of these generator bounds across factorizations. Use G=0 for ℓ=2 since denominators are odd. This is an upper bound, since componentwise maxima can allow a period divisor not simultaneously attained; it cannot wrongly reject an actual divisor.

The additive-budget recurrence is E(w,ℓ)=max(E(w−1,ℓ),max_{2≤k≤w}(E(w−k,ℓ)+G(k,ℓ))). For U take the maximum of U(w−1,ℓ), the I(j,h,ℓ) at jh=w, and E(w,ℓ)−b_ℓ for odd ℓ. For 2 omit that last expression. These bound the correct multiplicative order: any prime divisor q of a generator initially has ord_q(2)|j O_h, and raising q to a power can introduce only extra q-adic period, bounded by E(w,q)−b_q. The prime q need not itself be ≤2500 for this argument; its original period divides a generator exponent and any extra q-power cannot affect a tracked smaller coordinate. The tested order divisors themselves require only primes below ℓ.

The standalone sparse-knapsack implementation retains all nondominated (cost,valuation) knots, without saturating the valuations. It tests 365 odd primes ≥5 through 2500 and finds 39 eligible, including the already used fifth word. The independent second verifier takes the 38 claimed rows only, recursively gathers the primes from their multiplicative orders, and checks the full dense cost recurrence without skipping any weight or using the nondominance optimization. All 38 pass. For each chosen rotation the first verifier also recomputes cyclic runs directly from the padded binary string. Its exhaustive small check tests 180,070 signed cyclic-unit updates. The area budget and every cutoff in the table are summed as integer fractions.

For orientation, p=347 has d=0; choosing rotation 141 gives 101 cyclic runs. At p=2083 one has d=2, signed weight 9, and rotation 1007 gives 560 runs. The exact common area is

    1563305884113214999856773911258007115674256621095832107467326311459921241213609627782811
    /3836150739590261195316971727212636989864567808853249741845136387917535165503601064680.

Finally W₁(S)≥2^{ΣS} and W₃(T)<(n+2)!2^{ΣT}, giving the necessary area inequality used throughout. These are unbounded-cardinality mathematical statements and exact finite arithmetic for their constants; they are not stock-checker verdicts. No new claim, filing, or hosted job is made.
