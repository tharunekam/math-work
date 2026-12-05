# Classical totient equation with at most two prime divisors of n+1

**Theorem.** All positive integers n satisfying 2φ(n)=n+1 with at most two distinct prime divisors of n+1 are

    1, 3, 15, 255, 65535, 4294967295.

The argument uses the [classification for 4φ(m)=3m+1](../20261205T0536Z-fermat-support/rank-two-classification-independent-review.md), whose exact certificates allow arbitrarily many distinct primes in m. The classical list and related bounds on the prime divisors of n have a substantial earlier literature. [References and change of variable](classical-Lehmer-comparison.md)

## The part divisible by 3

A solution satisfies gcd(n,φ(n))=1, since a common divisor divides both n and n+1. In particular n is squarefree. If 3 divides n, put n=3m. Multiplicativity gives 4φ(m)=3m+1=n+1. The cited classification gives m=1, 5, 85, 21845 or 1431655765. Multiplication by 3 gives the last five displayed n. For each one, and for n=1, the certificate checks the factorization, the exact equation and the support of n+1.

## The part coprime to 3

All solutions are odd. Assume n>1 and 3 does not divide n. Every prime p dividing n is at least 5, and p−1 divides φ(n), hence n+1. For each factor with p−1 a power of 2, primality forces p=2^(2^j)+1 with j≥1. Indeed any odd divisor larger than 1 of the exponent would factor p. The product of 1−1/p over the pure factors of n is at least 3/4. Including every Fermat number of index j≥1, even the composite ones, gives the lower bound by the identity

    product from j=1 to k of 2^(2^j)/(2^(2^j)+1)
      = 3·2^(2^(k+1)−2)/(2^(2^(k+1))−1).

If n+1 is a power of two, this product already exceeds (n+1)/(2n) for n>2. If n+1 has an odd prime divisor q, its support is {2,q}. Each remaining prime p dividing n has p−1=2^a q^e, a,e≥1. Since 1/p<2^(−a)q^(−e), the sum of their reciprocals is at most 1/(q−1). For q≥5 this, the pure-factor bound and the inequality product(1−u)≥1−sum(u) give φ(n)/n≥(3/4)(1−1/4)=9/16. This exceeds (n+1)/(2n) for n>8.

For q=3 use a finite rectangle of possible factors p=1+2^a3^e, with 1≤a≤7, 0≤e≤4, p≥5. Trial division gives the eighteen primes in the transcript. Outside the rectangle, summing 2^(−a)3^(−e) over a≥8 or e≥5 bounds the reciprocal mass by (3/2)(2^(−7)+3^(−5))=371/20736. Multiply the exact Euler product from the finite list by 1−371/20736 to get a lower bound strictly above 51/100. Thus n≥51 is impossible, since (n+1)/(2n)<51/100 there. Direct gcd-counting for n≤50 with 3∤n leaves n=1. This also covers the small cases of the previous bounds.

An independent check split off the pure Fermat product and used only the seven mixed primes 7,13,19,37,73,109,433 in the rectangle 1≤a≤4, 1≤e≤3. The mixed tail is at most 43/864. This yields 111696143616/220411358713 > 38/75, sufficient for n≥75. Direct enumeration of the smaller 3-free integers gives n=1. The checks use different rectangles and thresholds.

The full classification is a paper result with exact integer certificates. The numerical script verifies the new finite inequalities, the small cases and all six witnesses; it uses the linked complete classification for the 3-divisible case. [Executable arithmetic](classical-rank-two.js) · [Transcript](classical-rank-two-stdout.txt)
