# A catalogue-independent lower bound from 12,705 proper factors

Suppose n is even and unitary perfect, v₂(n)=2m with m odd, and R is the sum of the full exponents of its repeated odd prime factors. Write Ω(m) for the number of prime factors of m with multiplicity. If Ω(m)>R+1, then
```
v₂(n) ≥ 3,550,472,576,807,618
max {odd prime p : p | n} > 2^84,267,107.
```
These constants have an elementary finite certificate. Neither numerical bound requires the completeness of the known Mersenne-prime list. The comparison of the two forced Mersenne primes with the catalogue is a separate conclusion in [the general repeated-prime argument](GENERAL-REPEATED-PRIMES.md).

The graph proof there gives an uncharged repeated level with q≥11 prime, s=q^k, k positive and odd, q≡29 modulo 30, and q^(k+1)|m. Its ordinary primes include the seven candidates with coefficient/offset pairs (2,1), (4,3), (8,1), (16,3), (32,7), (64,15), (128,31) at X=4^s. Both 2s+1 and 2s+3 are prime as exponents of Mersenne primes.

Put S=42,133,553. For k=1 and q<S, a sieve of q, 2q+1 and 2q+3 leaves exactly 12,590 choices. For odd k≥3, sieve all q≡29 modulo 30 with q^(k+1)<S². This leaves 105 choices at k=3, seven at k=5, two at k=7 and one at k=9. Of the 115, eight have s<S and the other 107 correspond to the earlier conditional [higher-power exclusions](higher-power-exclusions.json). These two sweeps cover both s<S and q^(k+1)<S²: for k≥3 and s<S one has q≤s and q*s<S². For k=1 both inequalities are just q<S.

In 12,704 cases the table supplies a proper divisor of one of the seven compulsory primes or its two compulsory prime exponents. Column form 0 through 6 refers to the seven pairs above in that order. Forms 7 and 8 refer to 2s+1 and 2s+3. The sole form 9 refers to 512X−127 at s=22,722,839, whose necessity follows below. Each integer in the divisor column is strictly between 1 and its target and is checked by integer modular powering.

## The remaining exponent 22,722,839

Use the path argument of [the conditional Cunningham theorem](CUNNINGHAM-CHAINS.md), with D=9. Here the requisite exclusions can be checked individually through binary degree 13. The two paths start with r=2X−1, h=4X−3 and p₃=8X−1. On the second path let p_d=1+2^(d−2)(4X−1). Potential other terminals 2^(2s+d)−1 of odd degrees 5,7,9,11,13 have composite exponents with respective proper divisors 3,5,7,3,157. For the small predecessor 2^k v−1, k must be odd and positive. Every transition with d+k≤13 other than the desired doubling on the second path has the following proper divisor, in order of increasing odd k.

| Vertex | k | Witnesses |
| --- | --- | --- |
| h | 1,3,5,7,9,11 | 5,17,5,257,5,17 |
| p₃ | 3,5,7,9 | 7,31,127,7 |
| p₄ | 3,5,7,9 | 7,31,83,7 |
| p₅ | 3,5,7 | 7,31,127 |
| p₆ | 3,5,7 | 7,31,127 |
| p₇ | 3,5 | 7,31 |
| p₈ | 3,5 | 7,31 |

The doubling from p₈ is also composite: 4^s≡56,088 modulo 58,967, and 512·56,088−127 is divisible by 58,967. If p₉ is absent, take the last consecutive vertex p_i with i≤8. In units of 1/(X−1), all known vertices of the two paths contribute at most 1−2^(−8). By the listed obstructions, either path's next vertex has degree at least 14 or uses multiplier at least X. Each remaining path segment contributes at most 2·2^(−14). Other terminals and their paths contribute at most (8/3)·2^(−14). This covers every vertex; the complement of the actual weight product is bounded above by this reciprocal sum. The resulting normalized upper bound is 1−43/12,288. The true normalized gap exceeds 1−3/X by the exact product-gap formula, and X>858. This contradiction excludes the last exponent.

We have s≥S and m≥q^(k+1)≥S². The compulsory ordinary prime 4X−3 already exceeds 2^84,267,107. This proves both inequalities.

## Replay

Run `python3 verify_elementary_supplier_factors.py` next to `elementary-supplier-factors.tsv`. The verifier independently enumerates admissible bases and uses integer modular powers for every row. The all-bases computation was repeated with a sieve of the three arithmetic progressions and with a direct odd-number sieve up to 2S+3. Both give the same 12,590 ordered bases; an independent modular computation reproduced all 25 transitions in the special case and the eight additional small higher powers. The SHA-256 of the complete integer table is cf0ddec0bf690596b15654571f003ff71f5b4eed8631608e81a179301dbb116f. The general forest and product-gap proof remains a written research argument pending formal verification.
