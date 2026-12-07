# Powerful integers whose largest prime factor is at most 2^26

An integer is powerful if p² divides it for every prime p that divides it. The full registered A226014 implication holds for all powerful odd n>1 whose prime divisors are at most 67,108,864. There is no bound on the exponents in the statement.

For a decimal pseudoprime n, each p^a exactly dividing n satisfies a≤v_p(10^{p−1}−1). Indeed, write d=ord_p(10). Both n−1 and p−1 are multiples of d and coprime to p, so odd-prime lifting of the exponent gives the same valuation v_p(10^d−1) for their two decimal powers minus one. Multiples of 5 fail the decimal condition.

Since a≥2 here, every prime factor must be base-10 Wieferich. The existing exhaustive sieve in prime_power_ratio_bound.js tested all 3,957,807 eligible primes up to 2^26. Only 3, 487 and 56598313 qualify. The recorded residues modulo their cubes show that each valuation is exactly 2. Thus n must be the square of a nonempty product of these three distinct primes.

A one-prime product fails the binary orbit alternative by the all-prime-power proof in prime_power_exclusion.md. Every square here fails the Mersenne alternative as well. For the four products with at least two primes the decimal hypothesis already fails. The column on the right is 10^{n−1} modulo n.

| Square root | n | Decimal residue |
| ---: | ---: | ---: |
| 1461 | 2134521 | 1812034 |
| 169794939 | 28830321310013721 | 100000000 |
| 27563378431 | 759739830530516021761 | 514295397527665978400 |
| 82690135293 | 6837658474774644195849 | 5750870166795511225792 |

To reproduce the prime screening, run `node prime_power_ratio_bound.js 67108864` and compare prime_power_ratio_bound.log. To reproduce the four residues, evaluate `pow(10, n-1, n)` on each reported n in Python. This argument does not require a classification of base-10 Wieferich primes above the sieve bound.
