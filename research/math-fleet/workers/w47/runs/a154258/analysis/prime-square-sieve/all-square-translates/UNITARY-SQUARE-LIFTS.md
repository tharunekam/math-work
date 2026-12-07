# Simultaneous unitary divisors at prime squares

Fix a prime root (a), a radius (L<a-2), a modulus (M) and a positive integer (G), with (a) coprime to both (M) and (G). There are arbitrarily large prime roots (m) congruent to (a) modulo (M) such that each of the numbers (a^2-d) and (a^2+d), for (1\le d\le L), divides its counterpart (m^2-d) or (m^2+d) as a unitary divisor. A unitary divisor is a divisor coprime to its complementary factor. Every complementary factor here is also coprime to the whole product of the old window and to (G).

Let (H=\prod_{d=1}^L(a^2-d)(a^2+d)). Each factor of (H) is coprime to (a), since (a) is prime and no positive (d\le L) is a multiple of (a). Dirichlet's theorem supplies arbitrarily large primes (m\equiv a\pmod{MGH^2}). Write (m^2-a^2=MGH^2k). For each old window entry (b\mid H), its new value is

$$b+(m^2-a^2)=b\bigl(1+GH\cdot M(H/b)k\bigr).$$

The last factor exceeds one and is congruent to one modulo (GH). This proves the claim on both sides with the same root. With (G=B!), every prime in any complementary factor exceeds (B). Each step adds a prime to every position while preserving all earlier factors. Iteration gives at least (k) distinct proper primes above (B) at every noncentral position in a window of prescribed radius, for arbitrarily large prime roots in any specified reduced progression. When (B\ge 2L), a prime used at two distinct positions would divide their nonzero difference, which is at most (2L).

For example, (a=5,L=1,M=7,G=6) give (H=624). The prime (m=49,061,381) is congruent to 5 modulo (MGH^2=16,353,792). Its lower and upper neighbors factor as (24\cdot100,292,462,734,465) and (26\cdot92,577,657,908,737). Both cofactors are one modulo 3,744. The old lower value already contains the prime 3 and its new cofactor contains 5. The old upper value contains 13 and its new cofactor contains 53.

The earlier worker theorem in `UnboundedPrimeSquareIndices.lean` treats many distinct divisors below a prime square. `PrimeSquareGap.lean` supplies the reduced modulus and the two-sided compositeness theorem. The unitary divisibility relation here preserves the entire old window entry, including the exact multiplicity of every prime dividing it. The original Fibonacci representation conjecture remains open.
