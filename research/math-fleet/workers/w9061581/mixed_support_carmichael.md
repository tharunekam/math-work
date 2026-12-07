# Two composite families in A226014

For odd n > 1, let t be the multiplicative order of 2 and let c be the first-return time in the registered binary orbit. The worker's orbit-cardinality identity gives c as the number of odd least positive representatives among the powers of 2 modulo n. In particular 0 < c < t, since 1 and 2 both occur. The first branch requires the odd part of n − 1 to be at most c. The second requires n + 1 to be a power of two. When 5 divides n, 10 has order zero in the multiplicative monoid modulo n, so the decimal hypothesis fails.

## Two prime factors with least prime at most 97

Suppose n = pᵃqᵇ with distinct odd primes p < q, both exponents positive, and p ≤ 97. Assume the decimal hypothesis, so 10ⁿ⁻¹ is 1 modulo n. For either prime ℓ dividing n, write d for the order of 10 modulo ℓ. The odd-prime lifting-the-exponent identity gives

    v_ℓ(10^(n−1) − 1) = v_ℓ(10^d − 1),

because d divides n − 1 and ℓ does not divide n − 1. The same valuation results with exponent ℓ − 1. Thus the exponent of p in n cannot exceed its exponent in 10^(p−1) − 1. For p = 3 this upper bound is two. For every other eligible p ≤ 97 it is one, as verified by modular exponentiation modulo p².

The order of 10 modulo q divides both n − 1 and q − 1 and consequently divides pᵃ − 1, since q ≡ 1 modulo q − 1. The valuation of 10^(pᵃ−1) − 1 at q is at least the valuation of 10ᵈ − 1 at q. It follows that qᵇ divides 10^(pᵃ−1) − 1.

For a = 1, the prior worker's complete factorizations in `small_semiprime_factors.json` have 149 entries q > p across 23 distinct p. Each entry has multiplicity one. The checker verifies all products and their recursive full-order primality certificates, checks all 149 candidates against the second branch, and checks every decimal-eligible candidate against the first branch. For the first branch, 97 fail the order bound, eight fail the exact balanced-orbit count, and one fails an exact binary word count. The binary digits of the period of 1/n count odd representatives because the emitted bit for a residue r is precisely the parity of 2r modulo n when the latter is taken in [0,n).

For the additional case pᵃ = 9, the factorization 10⁸ − 1 = 3² · 11 · 73 · 101 · 137 leaves n = 99, 657, 909, 1233. Direct iteration gives c = 15, 6, 145, 101, respectively. None meets either branch. This excludes the entire mixed family, with unbounded exponents and larger prime.

## Three-prime Carmichael numbers with least prime at most 5000

Let n = pqr be Carmichael with p < q < r primes and p ≤ 5000. Korselt's criterion gives r − 1 ∣ pq − 1, q − 1 ∣ pr − 1, and p − 1 ∣ qr − 1. Put k = (pq−1)/(r−1). Since r > q, one has 1 ≤ k < p. Reducing k(pr−1) = p(pq−1) + (p−1)k modulo q − 1 gives

    q−1 divides (p−1)(p+k).

Write g = gcd(q−1,p−1) and b = (q−1)/g. Then g divides p − 1 and b divides p + k, so b < 2p. These bounds make enumeration finite for a bounded p, with no prior restriction on the other two primes. For each g and b, the checker tests q = 1 + gb, the prescribed gcd, all 1 ≤ k < p congruent to −p modulo b, and the three original divisibilities. Conversely every admitted triple consists of three distinct primes and satisfies Korselt's criterion. The parameters are unique for each triple.

There are 4599 triples, and their products sum to 25506165276999980401475. None has n + 1 a power of two. Three contain 5. Among the remaining 4596, the odd part of n − 1 is at least lcm(p−1,q−1,r−1) in 4590 cases. This lcm bounds the order of 2 from above. Four more fail using the exact order. For the remaining n = 561, 1729, the exact orders are 40 and 36 and the first return is 18 in both cases. Neither product satisfies the first branch.

Run `node mixed_support_carmichael.mjs` from this directory to reproduce both results. The sieve and remaining trial divisions are deterministic. The bounds q < 2p² + 1 and r < 2p³ + 2 keep candidate factor computations below the exact-integer limit for JavaScript Number. Products of all three primes, modular powers, and certificate verification use BigInt. An independent enumeration by divisors of (p−1)(p+k) reproduced all 4599 triples and isolated the same two direct checks.
