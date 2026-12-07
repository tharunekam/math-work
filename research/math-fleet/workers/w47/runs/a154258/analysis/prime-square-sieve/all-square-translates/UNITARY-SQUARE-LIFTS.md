# Simultaneous unitary divisors at prime squares

Fix a prime root $a$, a radius $L<a-2$, a modulus $M$ and a positive integer $G$, with $a$ coprime to both $M$ and $G$. There are arbitrarily large prime roots $m$ congruent to $a$ modulo $M$ such that each of $a^2-d$ and $a^2+d$, for $1\le d\le L$, divides its counterpart $m^2-d$ or $m^2+d$ as a unitary divisor. A unitary divisor is coprime to its complementary factor. Here every complementary factor is also coprime to the whole product of the old window and to $G$.

Let $H=\prod_{d=1}^L(a^2-d)(a^2+d)$. Each factor of $H$ is coprime to $a$, since $a$ is prime and no positive $d\le L$ is a multiple of $a$. Dirichlet’s theorem supplies arbitrarily large primes $m\equiv a\pmod{MGH^2}$. Write $m^2-a^2=MGH^2k$. Each old window entry $b$ divides $H$, and its new value is

$$b+(m^2-a^2)=b\bigl(1+GH\cdot M(H/b)k\bigr).$$

The complementary factor exceeds one and is congruent to one modulo $GH$. Taking $G=B!$ forces every prime in this factor to exceed $B$. Each step adds a prime to every position while preserving the exact multiplicities of all primes in the previous value. Iterating gives at least $k$ distinct proper prime divisors above $B$ at every noncentral position in a window of prescribed radius. The prime roots may lie in any prescribed reduced progression. When $B\ge 2L$, a prime used at two distinct positions would divide their nonzero difference, which is at most $2L$.

For example, $a=5$, $L=1$, $M=7$ and $G=6$ give $H=624$. The prime $m=49,061,381$ is congruent to 5 modulo $MGH^2=16,353,792$. Its lower and upper square neighbors factor as $24\cdot100,292,462,734,465$ and $26\cdot92,577,657,908,737$. Both cofactors are one modulo 3,744. The old lower value contains the prime 3 and its new cofactor contains 5. The old upper value contains 13 and its new cofactor contains 53.

The earlier worker theorem treats many distinct divisors below a prime square. The unitary divisibility relation above preserves the entire old window entry on both sides of the square. The Fibonacci representation conjecture remains open. [Earlier one-sided result](../UnboundedPrimeSquareIndices.lean) · [Two-sided modulus lemma](PrimeSquareGap.lean)
