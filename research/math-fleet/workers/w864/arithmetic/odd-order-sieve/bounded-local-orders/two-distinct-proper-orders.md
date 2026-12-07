# Two distinct proper local orders must grow

Suppose k>1 is odd and N=k⁴+1 passes the base-three Fermat congruence. Put d=ord_N(3) and e(q)=ord_q(3) for odd primes q dividing N. A proper local order is an attained value e(q)<d. Write E₁>E₂ for the two largest distinct proper local orders. They always exist. In particular arbitrarily many prime factors at one order do not contribute extra values to this ranking.

Put M=N/2 and form A from the full prime powers of M with e(q)<d. The complementary factor is 1 modulo d, so d divides 2A−1, and A>1. The greatest common divisor of the proper orders is 1. Otherwise, for their common divisor g>1 every prime of A is 1 modulo g, whereas 2A−1 is divisible by g. Every order here is greater than 1, since an odd prime of order 1 would divide 2. Thus there are at least two distinct proper orders, and the proper orders cannot form a chain under divisibility.

For an integer K≥1 let C(K) be the product of the eligible prime powers in Φₑ(3), taken over e≤K coprime to six and retaining only odd primes 1 modulo 24 of exact order e. Each prime of N is prime to d because d divides k⁴. The order modulo q raised to its exponent in N equals e(q), so this formula retains all possible multiplicities.

Assume E₂≤K and write E=E₁. If E>K, split A=P Q into its prime powers of order at most K and its prime powers of order E. Then P divides C(K), Q≡1 modulo E, and E divides d. Therefore **E divides 2P−1**, and P>1. Also Q divides Φ_E(3) and so Q≤3^E−1. This bounds the largest proper order by 2C(K)−1 whenever E>K. Set H=max(K,2C(K)−1). In both cases, including E≤K, we have
`A ≤ C(K)(3^H−1), d ≤ 2C(K)(3^H−1)−1, N ≤ 3^d−1.`
The last inequality uses the global order itself and allows any number of primes at that order. Thus for fixed K there are only finitely many such k with E₂≤K.

Quantitatively let c=3 log(3)/(2π²). The cyclotomic-product estimate for C(K) in two-large-orders.md gives log C(K)≤(c+o(1))K². The displayed inequalities imply log log log k≤(c+o(1))K² along any unbounded sequence with K=E₂. Thus E₂≥(1−o(1))√(2π² log log log k/(3 log 3)). For E₁ alone, A divides C(E₁) directly, yielding E₁≥(1−o(1))√(2π² log log k/(3 log 3)). These estimates control distinct orders strictly below d.

## When the second-largest proper order is at most 28

Direct cyclotomic factorization through order 28 gives exactly the two eligible prime powers 797161 at order 13 and 363889 at order 19. Both occur only to the first power. If E≤235, proper-orders-235.md would force A to have the four prime factors of orders 31,49,49,217. The second-largest distinct proper order would be 49, which is impossible under the present hypothesis. Consequently E>235. Factor 2P−1 for each possible nonempty P and retain its divisors above 235 that are coprime to six.

| P | Factorization of 2P−1 | Possible E |
| --- | --- | --- |
| 797161 | 197 × 8093 | 8093, 1594321 |
| 363889 | 727777 | 727777 |
| 290078119129 | 202361 × 2866937 | 202361, 2866937, 580156238257 |

There are only these six possible largest proper orders, without placing an initial bound on E or d. Run `node two-distinct-proper-orders.js` for the complete small-support factorization and `node replay-two-distinct-orders.js` for the trial-divisor comparison. The 235-order subset certificate is a prerequisite. The six values are necessary possibilities and the full existence question is open.
