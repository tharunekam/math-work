# A power lower bound for prime roots at which every axis witness fails

Let Z(X) be the number of primes 23≤m≤X such that the original A154258 input m²+11 has **no odd prime witness at any ordinary or squared Fibonacci axis displacement**, with no restriction whatever on the competing indices. Then

    Z(X) ≫ X^0.998  for every sufficiently large X.

An effective version gives Z(X) ≫ X^0.997. More precisely the limiting lower exponent from the present seed is at least 1−64/32571. These are unconditional statements about actual prime roots and absence of every axis prime. They establish that any proof covering every original input needs genuinely nonaxis witnesses on this many roots already at the single prescribed offset 11. Whether every one of these inputs has an unrestricted prime witness is the unresolved registered question. The first 6,887 verified finite cases with actual nonaxis witnesses through one million are in 05a60cb38a5ffdb3d3acdee423fdf83f1c367c02 and ad8b3c8c9b2c126adebd605f799335d2809fd912.

## The certified base of an unlimited doubling construction

By the exact all-index classification 1283452d9153d950d13e103492d14097ab62c3a5, the only possible axis primes are the polynomial values m²+2−F_s for 3|s, m²+9−F_t² for 3∤t, and the five exceptional values with shifts +6,+4,+2,−24,−54. All values must be odd primes at least 3.

The independently replayed files in 3b31c1eff4f3a8749236b89d7522edf8def230e7 extend the full base computation 7447df0fd62499572675d9547418fe4aaa4b5655 by a factor 47. They give one reduced residue a_0 modulo an odd squarefree modulus M_0. Every prime at an axis on this class must have s≡±3 mod L_0 or t≡±4 mod (L_0/2), with

    L_0=101621520=16·27·5·7·11·13·47.

Every base modulus prime has Fibonacci period dividing L_0. The exceptions were eliminated including equality with the divisors themselves. The base projection modulo 13 is m²≡3. The two index families, evaluated at every eligible index over period 84 including the mod-3 index condition, **never give a value congruent to 1 modulo 13**. The explicit projected residues and the full initial small-prime exclusion are in the seed receipt.

## Two primitive divisors suffice at every subsequent level

Set L=2^j L_0 and k=L/2. Use two odd divisors

    d_o=97713=27·7·11·47,     d_s=2079=27·7·11.

By Carmichael's primitive divisor theorem choose primes q_o, q_s of respective exact Fibonacci ranks n_o=L/d_o and n_s=L/d_s. Both ranks are at least 1040; n_o is divisible by 16·5·13 and n_s also by 47. The lower bound excludes all exceptional indices. The two primes are distinct since the ranks differ.

For either q, the rank n divides q−(5/q). Indeed the ratio of the two distinct nonzero Binet roots in the finite splitting field has multiplicative order n. Frobenius fixes the ratio when 5 is a square and sends it to its inverse otherwise. Neither q=2 nor q=5 has such rank. Since 5|n, q≡±1 mod 5, so (5/q)=(q/5)=1 and q≡1 mod n. In particular both primes are 1 modulo 8 and 13, and q_s is also 1 modulo 5 and 47.

Write Q for the Fibonacci matrix [[1,1],[1,0]]. Because q|F_n, q does not divide F_(n/2), and F_n=F_(n/2)L_(n/2), we have Lucas trace L_(n/2)=0 modulo q. The determinant of Q^(n/2) is 1 since n/2 is even. Cayley–Hamilton gives Q^n=−I. Consequently Q^L=−I since L/n is odd. The order divides 2L and does not divide L, so neither q appears in the old modulus, whose individual periods divide L. Also Q^k has trace zero since it is an odd power of the trace-zero matrix Q^(n/2) with square −I.

Impose m²≡−4 mod q_o and m²≡−94/5 mod q_s. The first is a nonzero square since q_o≡1 mod 4. For the second, −1, 2, 5 and 47 are all quadratic residues modulo q_s by the above congruences and reciprocity. These are two compatible, reduced new CRT conditions. Choose either sign independently and keep the old class.

The unwanted ordinary lifts have indices L±3 mod 2L. Since Q^L=−I and F_(−3)=F_3=2, both give F_s≡−2 mod q_o, so q_o divides m²+2−F_s. The unwanted squared lifts have indices k±4 or 3k±4 mod 2L. The product formula 2F_(k+r)=F_k L_r+L_k F_r and L_(±4)=7 give F_(k±4)²=49F_k²/4. Since L_k=0 and L_k²−5F_k²=4 for k even, this equals −49/5 modulo q_s. Indices 3k±4 give the same squares by Q^(2k)=−I. Hence q_s divides m²+9−F_t² at all these lifts. Neither divisible value can equal its assigned divisor: both new primes are 1 mod 13 and the complete base projection excluded this value on both lines. The five original extras were already excluded forever. This proves the six-class induction at 2L, including every small-prime equality. The kernel of the congruence construction is finite arithmetic; the induction uses the mathematical primitive-divisor theorem.

## Choosing the level at a prescribed X

At level j write L_j=2^j L_0. Any prime root in the new class with m<F_(L_j/2−4) has no axis prime at all. Indeed s=3,t=4 give the composite m². For the next ordinary index s≥L_j−3 the Fibonacci term exceeds F_(L_j/2−4)² by the doubling identity; for t≥L_j/2−4 the squared term is already too large for a positive prime, as m+1≤F_t and m≥23.

Put σ=1/97713+1/2079=16/32571. Because each newly chosen prime is at most its Fibonacci number F_n<φ^n, summation of the geometric sequence L_0,...,L_(j−1) gives

    log M_j ≤ log M_0 + σ (L_j−L_0) log φ.

For large X take the least j with X<F_(L_j/2−4). Minimality and Binet give L_j log φ≤4 log X+O(1). Therefore M_j≤C X^η, η=4σ=64/32571<0.001966. The accumulated moduli grow to infinity, are reduced at the selected residues, and satisfy X≥M_j^8 for sufficiently large X. Every prime ≤X in the one selected class, except for at most the finitely many below 23, contributes to Z(X).

Maynard's *On the Brun–Titchmarsh theorem*, Theorem 3.3, gives π(X;q,a) ≫_ε X/(q^ε φ(q) log X) uniformly for q sufficiently large and X≥q^8. Taking q=M_j proves Z(X) ≫_δ X^(1−η−δ) for each δ>0 and hence the displayed 0.998 bound. Its threshold is ineffective. The effective Theorem 3.2 gives the same argument with loss q^(1/2)/log q, so every exponent below 1−3η/2 is available effectively; in particular 0.997. The construction itself does not use an exceptional-zero hypothesis.

For infinitude alone one can alternatively invoke Xylouris's explicit Linnik exponent 5.18 on the reduced class together with m≡−1 modulo a growing power of two of size O(L_j). The modulus then has an extra O(log L_j) in its logarithm; 5.18σ<1/2, so the obtained primes grow without escaping the obstruction window.

References: P. Pongsriiam, Fibonacci Quarterly, statement of Carmichael's Fibonacci primitive divisor theorem, https://www.mathstat.dal.ca/FQ/Papers1/57-5/pongsriiam.pdf . J. Maynard, Acta Arithmetica 157 (2013), Theorems 3.2 and 3.3, https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/en/publishing-house/journals-and-series/acta-arithmetica/all/157/3/83060/on-the-brun-titchmarsh-theorem (paper https://www.impan.pl/shop/publication/transaction/download/product/83060 ). T. Xylouris, Acta Arithmetica 150 (2011), Theorem 1.1, https://doi.org/10.4064/aa150-1-4 .

This is a written theorem and independently verified finite seed. It is not yet a full Lean formalization of the infinite result or a solution of unrestricted H2.
