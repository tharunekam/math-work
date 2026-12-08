# All prime characteristics and arbitrary high powers on an eight-spoke core

Write T_p for the Fibonacci state period at an odd prime p and L=40,112,098,026=6·7·11·13·17·19·23·29·31. Consider any finite family in which T_p/gcd(T_p,L) is either one or a power of a single prime at least (6,000,000,000)^3 **in value**. The underlying prime q can be any prime, including 2, 3 and the eight primes already in L. There is no bound on the number of primes, periods or exponents. Any prescribed forbidden residues for F_s+F_t^2 in these characteristics leave eligible pairs in either input parity. Relative to each fixed surviving core tuple, each extra prime coordinate retains at least
\[
2857656908999999809/143250000000000000000.
\]
Different external prime coordinates can be selected independently. This result also covers inert Fibonacci characteristics, which enter in the higher binary layers.

## Point and prime counts for a general base

The proof works over any fixed L divisible by 6. Fix an even ordinary index and a squared index modulo L. On one external q-coordinate, a prime with excess n=T_p/gcd(T_p,L)=q^e sees a uniformly distributed pair of independent digits modulo n. Write alpha,beta for the roots of the characteristic polynomial, with beta=-alpha^{-1}. The exceptional p=5 has state period 20 and cannot have the large excess considered here. Since L is even, the order of alpha^L is exactly n, by the state period definition and the diagonalization. Thus p is congruent to 1 or -1 modulo n. In the inert case Frobenius sends alpha^L to alpha^{-L}. The even ordinary coordinate x=alpha^s ranges over an order-n coset. The squared coordinate y=alpha^{2t} ranges over a coset of order d=n/g with g=gcd(n,2), each value occurring g times. The initial choices and the parities stay fixed while varying the digits.

Every prime in this layer divides every entry of the Fibonacci transition matrix to power Ln minus the identity. The square of the product of all K distinct primes therefore divides Lucas_(Ln)-2, the absolute determinant, which is positive and smaller than alpha^(Ln) for even Ln. Thus the binary logarithm of their product is less than 7Ln/20. The i-th integer at least two in the two residue classes ±1 modulo n is at least (n-1)i/2, hence at least ni/3 for n≥3. If K≥n then their product is at least (n/3)^K K! ≥ (nK/9)^K ≥ (n²/9)^K. If every nonempty layer has n≥R, then
\[
 K/n\le C=\max(1,7L/(20\ell)),\qquad \ell=\lfloor\log_2(R^2/9)\rfloor.
\]

Characteristics p≤8 n^(4/3) comprise at most 16 n^(1/3)+2≤18 n^(1/3) candidates. For each fixed squared digit, the ordinary equation x-x^{-1}=c has at most two roots. These primes cost at most 36 n^(-2/3) of the full digit grid.

For the larger p use Corvaja and Zannier, *Greatest common divisors of u−1, v−1 in positive characteristic and rational points on curves over finite fields*, JEMS 15 (2013), Theorem 4, DOI 10.4171/JEMS/409, pp. 1940–1941. On the normalization of the absolutely irreducible split-over-the-algebraic-closure curve
\[
 \sqrt{5}(x-x^{-1})+y+y^{-1}=b
\]
both coordinates have degree two and the four boundary places give \(2\le\chi\le4\). This holds on the singular levels by normalization. Different boundary valuation directions (1,1) and (1,-1) imply multiplicative independence. For coset representatives A,B take u=(x/A)^n and v=(y/B)^d. They are separating because their degrees 2n and 2d are prime to p. A finite extension of constants can be chosen to contain both cosets and all preimages of their finitely many common points. Theorem 4 requires no generation of the function field by u,v. Take the theorem parameter t=3/2. Its exact hypothesis is 8t³(deg(u)deg(v))² < (p+deg(u)+deg(v))³χ. The left side is at most 432 n⁴. For p>8 n^(4/3) the right side exceeds 1024 n⁴ since χ≥2. The number of coset pairs is at most
\[
 (91/24)(4nd\chi)^{1/3}\le(91/24)(16 n²/g)^{1/3}.
\]
Multiplying by g to restore the squared-digit multiplicity gives at most (91/6)n^(2/3) index pairs, since g≤2. Each affine solution has a preimage on the normalization; a geometric common zero counts at least once with multiplicity. This argument applies to split and inert primes alike.

The whole layer costs at most 36 n^(-2/3)+(91/6)C n^(-1/3). For n^(1/3)≥24 and C≥1 this is at most 16 n^(-2/3)+16 C n^(-1/3), since (5/6)C n^(1/3)≥20. The stated cutoff satisfies this inequality. For a general base use R≥24³ when invoking the latter simplified bound. Nonempty exponents are distinct, n≥R, and successive n increase by a factor of at least two. Since 2^(-2/3)<2/3 and 2^(-1/3)<4/5, the sum over all such exponents is at most
\[
 48 R^{-2/3}+80 C R^{-1/3}.
\]
The companion computes this fraction twice by integer arithmetic. At the stated L and R it is 140392343091000000191/143250000000000000000. The core theorem supplies at least one initial choice for both input parities. Lifting it on all extra prime coordinates proves the result. For q already dividing L, this simply chooses higher q-adic digits of the two fixed index residues. The Chinese remainder theorem on the prime-power factors makes the choices independent after fixing the core.

A version with interactions also follows. At the j-th step use the lcm of all previous period moduli as the current base L_j and enlarge it by a prime power. If every newly introduced period has large enough q-power excess that the displayed total charge is below one, it can be dealt with at this step. Later choices preserve these periods exactly. The earlier odd-split cutoff 5·10^26 remains stronger when q itself is large and the two-adic behavior is fixed.

For any fixed even modulus M supported on either new family of odd characteristics, every residue class has positive lower density of actual eligible prime–Fibonacci–squared-Fibonacci representations by the finite-admissibility criterion in PRIME-POWER-PEELING.md. The earlier pure-tower theorem (0750c8e7a1e37ab7c18be1c94b1e99d2ce385508) handles arbitrary towers over base six even at low exponent. The extension proved here allows simultaneous interactions with all eight core primes. The individual-prime conclusion for every integer is open.
