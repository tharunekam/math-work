# Independent paper review of the prime-power odd-part series at defect one

**Verdict: PASS for the stated counting and convergence theorems.** I checked the exact 6,807-byte UTF-8 manuscript in math-work blob `cbbb912e8ab636ffa24c1b57e3ae49debc29851c`, SHA-256 `7179f870b0b976fb428d30e2e6d84b500104533f8c27ba549821d4916a85a3bc`. For fixed odd prime ℓ, the number of actual solutions to 4φ(m)−3m=1 with 3m+1=2^T ℓ^b, b≥1, and J≤max(T,b)<2J is O_ℓ(J^(5/3) log(2J)). The total weight with this restriction on the odd part, summed over all ℓ, is finite. I found no missing hypothesis or necessary correction.

## Which primes and exponent pairs are counted

A common divisor of m and φ(m) divides 4φ(m)−3m=1. A square prime divisor of m would divide φ(m), so m is squarefree and φ(m)=∏_{p|m}(p−1). The ratio φ(m)/m>3/4 rules out both 2 and 3 as prime factors of m. The case m=1 has b=0 and lies outside the count. For p|m we have 2^Tℓ^b≡1 modulo p, so p divides neither 2 nor ℓ. The factor p−1 divides φ(m)=2^(T−2)ℓ^b, giving the claimed exponents a≥1 and e≥0. Every such p is at least 5, so the first dyadic log interval beginning at 1 misses no prime. A pair (T,b) determines m uniquely, whenever (2^Tℓ^b−1)/3 is an actual solution.

## Distinct primes versus all incidences

The congruences for N and p−1 give 2^(Te−ab)≡(−1)^b modulo p, using inverses only of units. If the determinant is nonzero, squaring and taking its absolute value yields ord_p(2) dividing 2|Te−ab|. This reasoning includes e=0 and negative determinants. Fermat's theorem also makes the order a divisor of 2^aℓ^e. On K≤log p<2K, a<2K/log 2 and e<2K/log ℓ. Since T,b<2J this bounds the order by C_ℓ JK. The inequality log p≤log(3m+1)<2J log(2ℓ) bounds every occupied K.

At a fixed order H the product of all distinct primes counted divides 2^H−1, even when different primes arise from different solutions. The sum of their logarithms is therefore at most H log 2. Among H=2^iℓ^j≤X, each fixed j contributes at most 2X in total, and there are O_ℓ(log(2X)) choices for j. Applying the bound at C_ℓ JK and using K≪_ℓ J gives O_ℓ(JK log(2J)). Independently there are O_ℓ(K²) exponent pairs (a,e) for p−1, and each determines at most one prime. Their logarithms total O_ℓ(K³). Both estimates concern the *same set of distinct primes*, so their minimum is valid.

For a fixed prime, the difference (v,w) of two admissible (T,b) pairs gives a congruence between two positive integers, made by placing each prime power on the side corresponding to the sign of its exponent. If the sup norm is <K/(2 log(2ℓ)), both integers are <p, including when one of them is 1. Congruence is then equality. Unique factorization for the distinct primes 2,ℓ gives v=w=0. Squares of side half this threshold cover [0,2J]² in O_ℓ((1+J/K)²) pieces. This is O_ℓ(J²/K²) because K≪_ℓ J. The bound counts every actual incidence at p even if p is nonproportional to some pairs and proportional to others. It imposes no uniform-distribution assumption.

For K≤√(J log(2J)) the incidence weight is O_ℓ(J²K). Above this threshold it is O_ℓ(J³log(2J)/K). Both dyadic geometric sums are O_ℓ(J^(5/2)√log(2J)). A missing dyadic range contributes zero.

## The contribution of one actual solution

Write g=gcd(T,b) and U=2^(T/g)ℓ^(b/g). Proportionality is equivalent to (a,e)=t(T/g,b/g) with positive integer t, since the reduced coordinates are coprime and positive. Thus p=U^t+1. An odd divisor of t greater than one would give a proper factor of p. Therefore t is a power of two. From U^t≡−1 modulo the odd prime p, the order of U divides 2t and does not divide t. All proper divisors of 2t divide t, so the order equals 2t, including t=1. Also U^g≡1 modulo p, hence 2t|g.

For a fixed m, distinct proportional primes have distinct t. If g is odd there are none. If 2^s exactly divides g with s≥1, the allowable t sum to at most 1+2+⋯+2^(s−1)=2^s−1≤g−1. The exact quantity contributed to log φ(m) by these primes is Σt log U, since φ(m) uses p−1. For the remaining primes, replacing log(p−1) by the larger log p gives a lower bound on their incidence weight of log φ(m)−(g−1)log U=log U−log 4. This uses squarefreeness and avoids any approximation of factor multiplicities.

For g≤J^(1/6), log U≥J log 2/g, so log U−log 4≥c J^(5/6) for all sufficiently large J with an absolute c>0. Division of the total incidence bound by this lower bound gives exponent 5/2−5/6=5/3. Bounded initial real J cause no difficulty since their exponent pairs lie in a fixed finite box.

## Arithmetic dependencies and the final sum

I rechecked the radical lemma in blob `e183585c4184fba577dce0a18902d4804c7c7895`. For an odd prime q|g, S=(U^q−1)/(U−1)>q divides 3m. Its q-adic valuation is zero if U≢1 mod q and one if U≡1 mod q, by expansion modulo q². A prime p≠q dividing S exists and has ord_p(U)=q. In particular p≠3, so p|m and q|p−1|φ(m)|U^g gives q|U. A factor 2 of g divides U already. Thus g=2^iℓ^j, including the trivial case g=1. This input concerns true solutions to the same equation.

For each fixed j, at most two powers 2^iℓ^j can lie in [Y,2Y). There are O_ℓ(1+log Y) choices of j. The geometric tail of their squared reciprocals is consequently O_ℓ(log(2G)/G²) for G≥2. For each g≥G the number of pairs with both coordinates positive, <2J and divisible by g is at most (2J/g)². Even counting a pair more than once only enlarges the estimate. Taking G=J^(1/6) gives O_ℓ(J^(5/3)log(2J)) for large gcd. In both regimes the per-solution weight 1/log²(8φ(m)) is O(J^(−2)) because 8φ(m)=2N. At J=2^h the total majorant is O_ℓ((1+h)2^(−h/3)), which converges.

The finite-base input in `b10ab9523a7d8fcb463c3e59a42357ceeef4286e` applies without a restriction on b. Allowed Fermat factors omit 2^32+1; the telescoping product therefore gives a Fermat totient ratio at least (3/4)(1+2^(−32)). All remaining primes use distinct (a,e) with both positive. Their reciprocal sum is at most 1/(ℓ−1). If ℓ>2^34, the product lower bound for φ(m)/m exceeds (3/4)(1+2^(−33)), forcing m<2^33/3 although ℓ≤φ(m)≤m. Thus only finitely many ℓ occur, so the ℓ-dependent constants cause no uniformity issue.

For the optional pure case, all p|m are distinct Fermat primes 2^(2^j)+1, j≥1. With I the index set, put s=Σ_{j∈I}2^j. The equation requires m=(2^(s+2)−1)/3, with exactly s/2+1 ones in binary. The product expansion gives exactly 2^|I| ones, as its subset-sum exponents are all distinct. Therefore Σ2^(j−1)=2^|I|−1, forcing I to be an initial segment. The composite fifth Fermat number limits it to lengths 0 through 4, whose Fermat factors are prime and whose products satisfy the equation. These five finite terms do not affect convergence.

This review uses deterministic inequalities on true factors of m. It assumes no density for the true solutions or for multiplicative orders. It certifies a paper result at defect one and centre 3/4 for a single odd prime base at a time. Unrestricted odd parts and the full Erdős 50 assertion remain open in this work.
