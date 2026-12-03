# Nonlinear constructions for the little-o upper variant of Erdős 126

Write P(A) for the union of the prime factors of sums of distinct members of a positive integer set A. The following are obstructions to two natural constructions. They do not resolve the little-o upper bound.

## Cartesian products of pair-sum matrices

Let A and B be sets of respectively at least four and at least two distinct rational numbers. There are no numbers c_ij and nonzero scalars w_ij satisfying

    c_ij + c_kl = w_ij w_kl (a_i + a_k)(b_j + b_l)

for every two distinct product vertices (i,j) and (k,l). Indeed, choose disjoint two-element sets I and K of A-indices and two B-indices J. Take the matrix with rows I×J and columns K×J. Its left side is the sum of two rank-one matrices. The right side, up to two invertible diagonal matrices, is a Kronecker product. Each of its 2×2 factors is nonsingular, because the determinant of the matrix (x_i+y_j) on two distinct x's and two distinct y's is (x_1-x_2)(y_2-y_1). The Kronecker product has rank four, giving a contradiction. The same proof works with independent nonzero row and column scalars. If the identity is required only when both i≠k and j≠l, four available indices in each factor suffice, using disjoint two-element column sets in both coordinates.

The result excludes the most direct scheme for multiplying clique sizes while taking unions of prime supports. Other schemes could alter the factorization on different edges.

## Reciprocal-exponential families have linearly many supporting primes

Let q=a/b>1 be rational in lowest terms, let E be a set of n≥2 nonnegative exponents, and let x_e=Cq^e+Dq^{-e} be distinct and positive, for arbitrary rational C,D. Any common rational scaling making all x_e into integers has at least n−4 distinct supporting primes. The coefficients, q, and exponents may all vary with n.

To prove the statement, absorb a common scalar to make C,D relatively prime integers (including the one-zero case). Put L=(ab)^{max E}, V_e=L(Cq^e+Dq^{-e}), and G=gcd_{e∈E}V_e. These V_e are integers. Every positive integral rational scaling of the vector is an integer multiple of its primitive integral representative V/G, up to sign. Thus it suffices to find supporting primes after division by G.

Let g=gcd{e-f:e,f∈E}, and let Δ be the set of positive differences. For d∈Δ outside the two potential exceptional indices d=1 and d=3, Bang–Zsigmondy supplies a prime p of multiplicative order exactly 2d for q mod p. In fact the primitive-prime exception at d=1 requires a+b to be a power of two, and the one at d=3 requires (a,b)=(2,1). In particular p is odd and p∤ab. For a pair e-f=d, q^e≡-q^f and q^{-e}≡-q^{-f} mod p. Hence p divides V_e+V_f.

If p divides G, then Cq^{2e}+D≡0 mod p for every e. Coprimality of C,D forces both to be units mod p in this case. Division gives q^{2(e-f)}≡1 mod p for every e,f. Thus d divides g. Every positive difference is a positive multiple of g, so this possibility costs only d=g. Distinct selected differences give distinct primes by their multiplicative orders. Finally |Δ|≥n−1 by subtracting the smallest exponent. This proves the bound |P|≥|Δ|−3≥n−4, independently of rational normalization.

When C=D≠0, the sharper bound |P|≥2n−5 holds. Normalize the common coefficient to 1. For e≠f let t=e+f>0. A primitive prime of order 2t makes q^e≡-q^{-f} and q^f≡-q^{-e}, so p divides V_e+V_f. A prime dividing G must again satisfy t|g. But t=e+f≥|e−f|≥g. Equality t=g forces one exponent to be zero, and then V_0=2L is a unit mod p. Thus there is no further loss from normalization. The distinct restricted exponent sums number at least 2n−3: in increasing order e_1<...<e_n use e_1+e_2,...,e_1+e_n,e_2+e_n,...,e_{n-1}+e_n. Discard at most the two exceptional t and get the asserted 2n−5. This covers the rational trace/cosh addition identity, including arbitrary sparse index subsets.

Primitive divisor theorem reference: K. Zsigmondy, “Zur Theorie der Potenzreste,” Monatsh. Math. Phys. 3 (1892), 265–284, https://doi.org/10.1007/BF01692444. A precise statement with both exceptions is Theorem 13 of K. Győry and C. Smyth, “The divisibility of a^n−b^n by powers of n,” https://webhomes.maths.ed.ac.uk/~chris/papers/n_squared6.pdf .

## Möbius transformation preserving the pair-sum divisor

For a Möbius map T(x)=(ux+v)/(wx+z) over Q with uz−vw≠0, the cleared numerator of T(x)+T(y) is

    2uw xy + (uz+vw)(x+y) + 2vz.

It is divisible by x+y in Q[x,y] precisely when uw=vz=0, by substituting y=−x. Nonzero determinant leaves exactly scalar multiplication and scaled inversion. This classifies the one-map transformations preserving the original pair-sum factor for a varying parameter. Even a second unrelated factor of controlled support would need a separate argument.

There is a cross-family identity T(x)−T(−y)=(uz−vw)(x+y)/[(wx+z)(z−wy)]. Thus T and its reflected companion −T(−x) can preserve cross edges of two copies of a clique. The within-copy sums involve the bilinear expression above, and there is no simultaneous factor-preservation except in the two classified cases, where the two copies coincide. This is the precise missing step in that doubling attempt.

## Other investigation

The fixed-period residue construction, symmetric-residue obstruction, and prime-power obstruction were communicated to the separate periodic-construction investigation. An independent exact enumeration found no improvement from moduli through 21. The small enumeration and the period analysis do not constrain general nonlinear sets.

Current conclusion: no construction produced uniform witnesses of prime-support size o(n/log n). The algebraic identities here exclude specific multiplication, trace and Möbius schemes, not the target.

## Polynomial-height obstruction from normalized differences

Let A consist of n≥2 distinct positive integers. Define H to be the largest primitive pair sum (a+b)/gcd(a,b) over distinct a,b, and let k=|P(A)|. Set

    S_n = sum_{odd primes p < 2n−1} [n−(p+1)/2] log p.

Then the following holds without any assumption on the size or common divisor of A:

    S_n < k { (n/2) log H + n log(2n) }.

In particular S_n~n² by the prime number theorem and partial summation. For H≤n^C with fixed C>0, one obtains

    k ≥ (2/(C+2)+o(1)) n/log n.

Consequently every family of positive little-o witnesses would have log H/log n tending to infinity. Allowing some large primitive sums with special factorization does not suffice if these still have a uniform polynomial height. The conclusion also applies to witnesses containing zero by deleting zero, as long as the height is taken over the remaining positive elements.

Proof. For each prime p let

    D_p = sum_{a<b in A} [v_p(a+b)−v_p(b−a)].

The finite total sum of D_p log p is strictly positive since a+b>b−a for positive a. For fixed p∈P, pairs with v_p(a)≠v_p(b) contribute zero. Work in each remaining class of common valuation v, writing a=p^v a' with a' a p-adic unit. At fixed depth j≥1 partition the a' by residue modulo p^j. The pairs counted positively in the depth-j difference satisfy a'≡−b', and the pairs counted negatively satisfy a'≡b'. On a two-element orbit of negation with counts x,y the signed count equals

    xy−binom(x,2)−binom(y,2)=(x+y−(x−y)²)/2 ≤ (x+y)/2.

On any self-opposite residue class the contributions cancel. Summing classes and valuations bounds the signed count at every depth by n/2. If p^j>H there is no positive contribution: p^j dividing a'+b' implies it divides (a+b)/gcd(a,b), as the remaining common factor of a',b' is a p-adic unit. Therefore D_p log p ≤ (n/2)log H.

If odd p∉P, at most one element of A vanishes mod p. The other elements occupy at most (p−1)/2 nonzero residue classes because two opposite nonzero residues would supply a sum divisible by p. Thus the number of pairs with equal nonzero residue is at least n−1−(p−1)/2. Each adds at least one to v_p(b−a), hence D_p≤−(n−(p+1)/2) for these p; every other missing prime has D_p≤0. On combining these contributions, positivity gives

    0 < (nk/2)log H − S_n + sum_{p∈P, odd p<2n−1} [n−(p+1)/2] log p.

Bound the last sum by kn log(2n). Finally Chebyshev theta(x)~x and sum_{p≤x} p log p~x²/2 give S_n~n².

A one-level refinement uses the largest normalized difference H_minus=max |a−b|/gcd(a,b). Every prime in (H_minus,2n−1) belongs to P except possibly 2, since a collision at equal nonzero residues implies p divides a positive normalized difference. This sometimes gives a better constant. For the positive Farey rectangle of all reduced fractions u/v with u≤U, v≤V, cleared by one denominator, normalized differences are |uv'−u'v|/gcd(uv',u'v), bounded by UV. Its cardinality is (6/π²+o(1))UV as min(U,V) tends to infinity (standard coprime-pair count). Thus P contains a prime interval of length (2−π²/6+o(1))n. This case is subsumed qualitatively by the more general polynomial-height theorem.

## Height reduction for arbitrarily positioned dense progressions

Suppose A={T+d u_i:1≤i≤n}, all positive, where T≥0, d>0, and the distinct integers u_i lie in [0,L]. There is no restriction on the size of T or d. Write a*=max A, h=gcd(2T,d), m=n−1, and b_i=(a*+a_i)/h for a_i≠a*. All these integers have prime support contained in P(A) and lie between a*/h and 2a*/h. Their common step d/h is coprime to their fixed residue 2T/h and thus coprime to every b_i.

Set X=2a*/h. At every p dividing some b_i, at most 1+floor(L/p^j) of the b_i vanish modulo p^j, because their offsets are distinct, lie in an interval of length L, and their common step is a unit modulo p. Subtracting the largest single valuation, the remaining valuation is bounded by sum_{j≥1}floor(L/p^j)=v_p(L!). This proves

    product_i b_i divides lcm_i(b_i) · L!.

Since each prime contributes at most X to lcm_i(b_i), while each b_i≥X/2, the result is

    (n−1−k) log X ≤ log(L!) + (n−1) log 2.

Furthermore gcd(A)≥gcd(T,d)≥h/2, so H≤2a*/gcd(A)≤2X. For any fixed c and L≤cn, this yields H=n^{O_c(1)} provided k≤n/2 and n grows. The polynomial-height obstruction then gives k≫_c n/log n. Larger k already satisfies the conclusion. In particular the unbounded scale or offset in such an arithmetic progression cannot supply the superpolynomial primitive height needed for little-o witnesses.

The same argument permits more general normalized offset sets U. For each prime pick an index s attaining its maximum valuation in the list b_i. Since v_p(b_i)≤v_p(b_s) and p is a unit in the step, its valuation at i≠s is bounded by v_p(u_i−u_s). Consequently product_i(b_i)/lcm_i(b_i) divides the least common multiple over s of the positive integers product_{i≠s}|u_i−u_s| (use the m anchored indices or all n). Hence log of this lcm may replace log(L!). Any offset families with this quantity O(n log n) enjoy the same height reduction, even if the full width bound is poor.

For fixed periodic profiles this also records an unconditional consequence: with n~δX and support asymptotic k~(2X/log X)E_u[1/h(u)] in the notation of the separate periodic note, H≤2X and the polynomial-height inequality imply E_u[1/h(u)]/δ≥1/3, for every modulus and every nonempty residue profile.

## Superpolynomial prime powers and disjoint high-valuation edges

For each supporting prime p define Q_p as the largest p-part of any primitive pair sum (the p-part is p^{v_p}). This definition allows Q_p=1 if p occurs only in common factors. The depth-j cutoff in the proof uses only p^j>Q_p, giving the stronger bound

    D_p log p ≤ (n/2) log Q_p.

Consequently the polynomial-height obstruction holds verbatim with Q=max_p Q_p replacing H. For any sequence k=o(n/log n) it is necessary that log Q/log n tend to infinity. In particular every fixed C>0 has the following property. On the n vertices, join a,b if some primitive prime-power factor of a+b exceeds n^C (equivalently a prime-power factor of (a+b)/gcd(a,b) exceeds n^C). This graph has independence number o(n): any contrary independent sets of size m≥δn have Q≤n^C≤m^{C+1} eventually, and supports at most k=o(m/log m), contradicting the polynomial-Q bound.

For each supporting prime p form the subgraph with just its edges at this threshold, and let ν_p be its maximum matching size. Taking both endpoints of a maximum matching for each p gives a vertex cover of the union of size at most 2 sum_p ν_p. Hence

    sum_p ν_p ≥ (n−o(n))/2.

Some individual prime must therefore divide the primitive sums of at least (1−o(1))n/(2k) disjoint pairs to powers exceeding n^C. Which prime works may depend on C.

One may also strengthen the size of the whole prime-power budget. For odd p absent from P, let m=n−1. At least m nonzero elements occupy at most (p−1)/2 classes. Cauchy–Schwarz gives a minimum of m²/(p−1)−m/2 equal-residue pairs, so

    −D_p log p ≥ [m²/(p−1)−m/2] log p.

For p≤n the right side is positive and decreases with p≥3, since log x/(x−1) is decreasing. Omitting any k primes from the sum loses no more than omitting the first k odd primes. With t the kth odd prime and t<n, positivity of the real product thus gives

    (n/2) sum_{p∈P} log Q_p ≥ m² [log(n/t)+O(1)] − O(n²).

Here sum_{t<p≤n} log(p)/(p−1)=log(n/t)+O(1) is Mertens's first theorem, uniformly in t, and theta(n)=O(n). Therefore for k=o(n/log n) necessarily

    sum_{p∈P} log Q_p ≥ (2−o(1)) n log(n/t).

As t~k log k for growing k, an individual power satisfies log Q ≥ (2−o(1))(n/k) log(n/t). This estimate does not cap Q in terms of n. Arbitrarily deep, many-edge congruences at the supporting primes are still the missing case.

The high-power degree condition can also be sharpened at every fixed threshold T=n^C≥4. For a vertex a let d(a) denote the number of distinct supporting primes p for which at least one incident primitive sum has p-part exceeding T. For each p, let j be the smallest integer with p^j>T. Its edges come only from equal v_p classes; after stripping the common power, they join opposite residue classes mod p^j. No unit is self-opposite at this modulus. Each high-power subgraph is thus a disjoint union of bipartite pieces. Choose one side independently and uniformly from each nonempty piece and discard its opposite side. The expected size of the independent set retained for all p is Σ_a 2^{−d(a)}≥n·2^{−(Σ_a d(a))/n}. A retained m-set has all primitive prime powers ≤T and at most k supporting primes. The finite height bound gives m≪_C k log n for m large enough (and an absolute additive constant for small m). Thus

    (1/n) Σ_a d(a) ≥ log₂[n/(O_C(1+k log n))].

In particular a putative sequence with k=o(n/log n) requires the average number of *different* superpolynomial-threshold p-adic incidences per vertex to diverge for every fixed C. In the quadratic-scale case k=O(√n), the right side grows on the order of log n.
