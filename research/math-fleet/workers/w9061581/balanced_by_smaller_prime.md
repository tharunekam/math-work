# Balanced semiprimes, exhausted by their smaller prime

Suppose n=pq where p<q are odd primes, and let d be the order of 2 modulo n. Assume the true cycle length is c=d/2. This includes every orbit containing −1. We use only the equality 2c=d, so other orbits with the same balance are covered.

If n is an A226014 cycle counterexample, both d and the order of 10 modulo n divide n−1. Put g=gcd(p−1,q−1). The semiprime identity [proved here](balanced_semiprimes.md) gives gcd(n−1,lcm(p−1,q−1))=g. Thus both orders divide g. The cycle equation says n−1 is d times a power of 2, and d | g | n−1. We obtain

    n = g·2^h+1,     n | 2^g−1,     n | 10^g−1.

Here h≥1 because n>g+1. In particular h<g, and for a fixed smaller prime p we need only g | p−1 divisible by both ord_p(2) and ord_p(10). The congruence p | n imposes 2^h ≡ −1/g modulo p.

If g has an odd prime factor then

    h² ≤ g·ceil(log₂ g).

To prove this, write g=kh+r with 0≤r<h. We already have h<g, so k≥1. Since g·2^h≡−1 mod n and 2^g≡1 mod n, we have n | 2^r−(−1)^k g^k. This difference is nonzero: its terms have opposite signs for odd k, and g^k has an odd prime factor for even k. If h²>g·ceil(log₂g) then k log₂g < h, so g^k<2^h. The absolute difference is at most 2^r+g^k < 2^(h+1) < n. This contradiction proves the bound.

If instead g is a power of 2, n−1 is a power of 2. The exact [cycle calculation](fermat.md) forces n=2^H+1 with H a power of 2. The divisor p then satisfies ord_p(2)=2H. Indeed 2^H≡−1 mod p, and every proper divisor of 2H divides H. Hence the only possible h is ord_p(2)/2 − log₂(g).

The checker enumerates the smaller primes, admissible g and all remaining congruence classes of h in these explicit bounds. It verifies the candidate product has the stipulated gcd, followed by both necessary modular tests. No factoring assumption on the putative second factor is needed to rule a product out. Modular arithmetic in the sieve on p uses integers below 2^53; all calculations on n and q use BigInt.

There is no balanced semiprime counterexample with p≤10,000,000, with no upper bound on q. This covers all balanced products of two distinct primes up to 10^14. Prime powers, unbalanced semiprimes and the independent Mersenne branch are outside this particular result.
