# Odd prime-factor directions and fixed-support density at defect one

Paper deductions for the fixed centre 3/4, 4 December 2026. Throughout, m is an actual solution of 4φ(m)−3m=1; thus m is squarefree, gcd(m,6)=1, N=3m+1=4φ(m), and its weight is 1/log²(2N). All logarithms are natural. The results concern the single positive defect in this equation.

**Theorem 1.** The full weight series converges on the class where the odd parts of the integers p−1, p|m, generate a group of multiplicative rank at most one. The odd part of φ(m) may have several different prime divisors in this class. There is no prescribed support, or bound on the number of factors of m, in the hypothesis.

**Theorem 2.** Fix a finite set S of s≥2 primes containing 2. In the class N=∏_{q∈S}q^{n_q}, the number of actual solutions in the exponent block J≤max n_q<2J is o_S(J^s). For any fixed ε>0, there are only finitely many such solutions having a prime divisor p|m with p>N^ε and p−1 multiplicatively independent of N.

**Theorem 3.** Fix distinct odd primes ℓ,r and a positive integer c. For N=2^T ℓ^b r^c with b≥1, the number of actual solutions in J≤max(T,b)<2J is o_{ℓ,r,c}(J²), even if the vectors of odd valuations of p−1 have rank two. Let D(m) be the maximum of log p over p|m for which p−1 and N are multiplicatively independent, taking zero if this set is empty. For every fixed δ>0, the true weight converges on the subclass

    D(m) ≤ log N / (log log N)^(1+δ).                                  (A)

In this fixed-c class every solution of sufficiently large height has D(m)=o(log N) uniformly in the sense explained below. The resulting qualitative estimate alone does not give convergence without (A).

## The rank-one odd-part condition

Let the odd parts h_p of p−1 generate rank one, and suppose some h_p>1. In the finite set of primes dividing their product, take one nonzero vector of valuations and divide its coordinates by their gcd to get a primitive nonnegative vector v. Rank one forces every valuation vector to be a rational multiple of v, and this multiple is an integer by Bézout's identity for the coordinates of v. Nonnegativity forces that integer to be nonnegative. Thus there is a primitive odd integer u≥3 such that

    p−1=2^a u^e    (a≥1, e≥0),       N=2^T u^B    (B≥1).

Although u initially depends on m, it is bounded by 2^34. Indeed all Fermat-type factors with e=0 are among 2^(2^j)+1, j≥1 since 3∤m. The composite candidate at j=5 is missing. The identity ∏_{j≥1}(1+2^(−2^j))=4/3 gives φ(F)/F≥(3/4)(1+2^(−32)) for their product F. Each remaining p is given by a distinct pair a,e≥1, so their total reciprocal sum is less than ∑_{a,e≥1}2^(−a)u^(−e)=1/(u−1). Taking the product of their factors 1−1/p lowers φ(m)/m by a factor at least 1−1/(u−1). If u>2^34, the resulting ratio exceeds (3/4)(1+2^(−33)), since (1+4v)(1−v)>1+2v for v=2^(−34). The equation φ(m)/m=3/4+1/(4m) would give m<2^33/3, whereas u≤φ(m)≤m. This bound on u uses no primality of the primitive base.

Here are the modifications to the two-coordinate count, established for prime u in cbbb912e8ab636ffa24c1b57e3ae49debc29851c, reviewed in eb7bee3506ccc4b2b4fe36bed5b7a121a6a4216a. Fix u and write k=ω(u). Smooth integers with prime support contained in {2}∪supp(u) have

    ∑_{h≤X, smooth} h ≪_u X (log(2X))^k,
    ∑_{h≥Y, smooth} h^(−2) ≪_u (log(2Y))^k/Y²,          X,Y≥2.      (B)

There are O_u((log(2X))^k) choices of the exponents at the odd primes through X; summing powers of two for each choice gives the first estimate. Likewise each dyadic interval in h has O_u((log(2X))^k) choices there, giving the second by geometric summation.

For J≤max(T,B)<2J and a dyadic K≤log p<2K, p|m gives N≡1 and 2^a u^e≡−1 modulo p. If Te−aB≠0, then H=ord_p(2) divides 2|Te−aB|≪_u JK. Its prime support is contained in that of 2u since H|p−1. Grouping such primes by H makes their total log p at most ∑_H log(2^H−1)≪_u JK(log(2J))^k by (B), as K≪_u J. The direct count of (a,e) also bounds their total by O_u(K³). Each p is incident with O_u((J/K)²) possible exponent pairs: two sufficiently close pairs would give a congruence between distinct integers of the form 2^i u^j, after clearing negative exponents, both <p. Unique factorization assures the multiplicative independence of 2 and the odd base u. Thus the total log p over nonproportional incidences is

    ≪_u ∑_K (J/K)² min(K³, JK(log(2J))^k)
    ≪_u J^(5/2)(log(2J))^(k/2),

by the dyadic split at sqrt(J(log(2J))^k).

Put g=gcd(T,B) and U=2^(T/g)u^(B/g). For a proportional pair (a,e)=t(T/g,B/g), p=U^t+1 can be prime only for t a power of two. The order of U modulo p is then 2t and divides g. The sum of these distinct t's is ≤2^v₂(g)−1≤g−1. Squarefreeness and φ(m)=N/4 consequently force the total nonproportional log p to be at least (log N)/g−log 4. If g≤J^(1/6), this gives O_u(J^(5/3)(log(2J))^(k/2)) solutions by the incidence bound. For g>J^(1/6), the defect-one exponent-radical lemma of e183585c4184fba577dce0a18902d4804c7c7895, reviewed in 725e9a3b37b5221421a880211834374df9df082a, gives rad(g)|U and hence support(g)⊆support(2u). Counting at most (2J/g)² pairs per g and using (B) gives O_u(J^(5/3)(log(2J))^k) solutions. Multiplying by O(J^(−2)) and summing dyadic J proves convergence for each u, and there are finitely many u. Rank zero is the finite pure Fermat family in the previously reviewed defect-one calculation. This proves Theorem 1.

## A fixed finite support and the size of the independent prime factors

Use the integer S-unit gcd theorem of Corvaja and Zannier. For a fixed finite set of primes S and every ε>0, there are at most finitely many multiplicatively independent pairs of positive S-unit integers x,y with gcd(x−1,y−1)≥max(x,y)^ε. This integer consequence, including the finite exceptions, is explicitly stated in their introduction and follows from Corollary 1. Source: P. Corvaja and U. Zannier, “A lower bound for the height of a rational function at S-unit points”, arXiv:math/0311030v2, pp. 1–2, https://arxiv.org/pdf/math/0311030 .

Apply it with x=N and y=(p−1)². Both are positive S-unit integers, since p−1|φ(m). The congruences p|N−1 and p|(p−1)²−1 imply p≤gcd(x−1,y−1). Multiplicative independence of N and p−1 is equivalent to that of x,y. Also max(x,y)≤N². Thus for any η>0 one has log p≤η log N for all independent prime divisors except those of finitely many m. The first coordinate x determines m, so finite exceptional pairs give finite exceptional m. Equivalently D(m)/log N→0 uniformly along actual solutions for this fixed S. This proves the finiteness assertion in Theorem 2 in any fixed rank. No estimate uniform in S or effective in η is required or obtained.

For the density assertion, put g=gcd_{q∈S}(n_q) and U=N^(1/g). Zero coordinates may be included since N>1. If p−1 and N are dependent then the nonnegative valuation vector of p−1 is t times the primitive vector of U for an integer t≥1, by the same Bézout argument. Thus p=U^t+1. As before the sum of these distinct t is ≤g−1. It follows for every solution that

    ∑_{p|m, independent} log p ≥ (log N)/g − log 4.                    (C)

In J≤max n_q<2J one has log N comparable to J with constants depending on S. Fix G≥1. Solutions with g>G number O_s(J^s G^(1−s)), since the number of coordinate tuples all divisible by a particular integer d≤2J is O_s((J/d)^s), also with zero coordinates, and s≥2.

For g≤G, (C) supplies at least c_S J/G total independent log p on sufficiently large blocks, for fixed G. For each such prime with K≤log p<2K there are O_S(K^s) choices of p−1, since each of its S-valuations is O_S(K). For a given p, the number of exponent points satisfying ∏q^{n_q}≡1 modulo p in the block is O_S((J/K)^s) for K≪_S J. To verify this packing bound, two integer vectors whose coordinates differ by less than K/(2∑_{q∈S}log q) give, on taking their difference and clearing negative exponents, two integers ≤exp(K/2)<p. Congruence implies equality and unique factorization makes the vectors identical. Cover the exponent box by small cubes. The weighted independent incidences at that K therefore total O_S(J^s K). For every fixed η>0 the S-unit theorem places all such K≤O_S(ηJ) on sufficiently large blocks. Summing dyadic K costs O_S(η J^(s+1)). After division by (C), the count for g≤G is O_S(Gη J^s). Thus the limsup of the count divided by J^s is O_S(G^(1−s)+Gη). First send η to zero at fixed G and then send G to infinity to prove Theorem 2.

## A genuinely three-prime fibre with one fixed exponent

With N=2^Tℓ^b r^c, fix the positive c. The exponent g=gcd(T,b,c)≤c, so (C) is ≫_{ℓ,r,c}J at large J. For p−1=2^aℓ^e r^f we have 0≤f≤c because p−1|φ(m). There are only O_{ℓ,r,c}(K²) candidates at a dyadic K. At fixed c, packing the (T,b) plane still gives O_ℓ((J/K)²) pairs per prime: division cancels the common r^c, and p∤r since N≡1 modulo p. Thus, for any 1≤Z≪_{ℓ,r,c}J, the number of such solutions all of whose independent primes have log p≤Z is

    O_{ℓ,r,c}(J Z).                                                   (D)

Indeed their total independent weighted incidences are O_{ℓ,r,c}(J²∑_{dyadic K≤Z}K)=O_{ℓ,r,c}(J² Z); divide by (C). Taking Z proportional to ηJ, applying the fixed-support S-unit theorem, and then η↓0 gives o(J²). The same holds for c varying in any fixed finite positive range. Under (A) we may instead use Z of order J/(log J)^(1+δ). Each J block then contributes O_{ℓ,r,c,δ}((log J)^(−1−δ)) to the weight. This is summable for J=2^h and proves Theorem 3.

The elementary two-exponent order bound addresses a different issue from D(m): in three coordinates, combining the two congruences at one p generally leaves a second independent base in the modular power. Congruences attached to different p have different moduli. Rank two of the odd projections supplies no third congruence at the same p. Even c=1 permits the two independent odd directions (1,0),(0,1). The fixed-support gcd theorem supplies no summable rate for D(m)/log N, and the block estimate o(J²) alone permits divergent weight. Thus condition (A) can be removed for the rank-one class by the elementary incidence proof, but full summability for an unrestricted fixed-c rank-two fibre, and a fortiori arbitrary odd parts and Erdős 50, remains open in these arguments.
