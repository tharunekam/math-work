# The quotient in the companion Lehmer divisibility with at most three successor primes

Let n be positive, let φ(n) divide n+1 and suppose n+1 has at most three distinct prime divisors. **Every such n except 2 satisfies 2φ(n)=n+1.** At n=2 the quotient is 3. Equivalently, if n>2 and (n+1)/φ(n)≥3, then n+1 has at least four distinct prime factors. This concerns the full companion divisibility, allowing an unknown integer quotient and no upper bound on the prime factors of n.

Write N=n+1, k=N/φ(n). Since φ(n)≤n, we have k≥2. Also gcd(n,φ(n))=1, hence n is squarefree. An even n>2 would share the factor 2 with φ(n), which is even. For odd n the support of N is 2 and at most two odd primes. Every p|n has p−1 dividing N. Thus bounding the Euler factors of every possible prime of n suffices, with no assumption about k.

**When 3 does not divide N.** If p−1 is a power of two, p is a Fermat prime. The product of the Euler factors of all such p dividing n is at least 1/2: include 3 and all Fermat numbers, and telescope the finite geometric product. For the remaining p write p−1=2^a u, where u>1 only involves the odd primes in N. For a fixed u, one of the two parities of a makes p a multiple of 3. Since u>1 such a candidate exceeds 3, so it is composite. The sum of 2^(−a) over the allowed positive a is at most 2/3. The geometric sum of 1/u over all possible u>1 is at most (5/4)(7/6)−1=11/24, by distinctness of the odd bases and their lower bounds 5 and 7. With fewer odd bases this sum only decreases. It follows that the sum of 1/p over nonpure candidates is at most 11/36. The whole Euler product satisfies φ(n)/n≥(1/2)(1−11/36)=25/72.

**When 3 divides N.** Now 3 cannot divide n. Candidates with p−1 involving only 2 and 3 contribute at least B, the explicitly certified product on the eighteen primes in the 7-by-5 rectangle multiplied by 1−371/20736. Its derivation and the complete rectangular tail bound appear in the [rank-two argument](classical-rank-two.md). The exact value is greater than 51/100. If N has an additional odd prime s≥7, the candidates whose p−1 involves s have total reciprocal mass at most

    sum over a≥1, e≥0, f≥1 of 2^(−a)3^(−e)s^(−f) = 3/[2(s−1)] ≤ 1/4.

The product is then at least 3B/4 > 25/72. If s=5, the known divisor 5 of N cannot divide n. Its factor was included in the rectangle that defines B, so the 2,3 part alone contributes at least (5/4)B. The remaining factors have total mass at most 3/8, giving an overall lower bound (25/32)B > 25/72. If s is absent, B alone suffices.

Thus every odd solution has φ(n)/n≥25/72. For n≥25 this exceeds (n+1)/(3n), so k cannot be 3 or larger. Counting the units directly for each smaller n gives the pairs (n,k)=(1,2),(2,3),(3,2),(15,2). This proves the quotient assertion.

Combining this result with the [two-prime classification](classical-rank-two.md) shows that **the full divisibility φ(n)|n+1 with at most two primes in n+1 holds exactly for 1, 2, 3, 15, 255, 65535 and 4294967295**. The six odd witnesses have successor a power of two. The even witness has successor 3. All these witnesses are classical.

[Exact arithmetic](companion-quotient.py) · [Transcript](companion-quotient-stdout.txt) · [Earlier work on the companion problem](classical-Lehmer-comparison.md)
