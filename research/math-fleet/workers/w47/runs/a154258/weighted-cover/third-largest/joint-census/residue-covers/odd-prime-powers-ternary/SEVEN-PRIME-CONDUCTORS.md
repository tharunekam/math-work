# Mixed seven-adic and ternary conductor bounds

Every participating odd prime contributes one arbitrarily selected excluded residue. Let $d_p=T_p/\gcd(T_p,6)$ be the prime's normalized Fibonacci pair period. The regular primes with $d_p\mid 2\cdot3^j$ for some $j$ are always permitted. In addition, allow every prime whose normalized period divides $2\cdot7^m3^j$ for exponents in the stated ranges. For each finite collection of participating primes, the following fractions of admissible index pairs survive.

| Maximum seven exponent | Maximum three exponent | Even input | Odd input |
|---:|---:|---:|---:|
| ∞ | 6 | 0.835852% | 4.183065% |
| 4 | ∞ | 2.108265% | 5.455477% |
| 5 | 9 | 0.627233% | 3.974446% |
| 6 | 7 | 0.966723% | 4.313935% |
| ∞ | 8 | — | 0.526099% |
| 5 | ∞ | — | 1.297724% |
| 6 | 11 | — | 0.395075% |
| 8 | 9 | — | 0.100471% |

An infinity symbol allows every nonnegative integer exponent. A dash records a nonpositive lower bound for that parity. Positive percentages are rounded down from the common rational denominator in `seven-prime-conductors.json`. This result concerns modular covers of the Fibonacci sum set.

The certificate combines four independently reproducible computations.

1. The 29 primitive cofactors in `seven-progression-products-22.json` and `seven-additional-products.json` have exact modular sieve products at multiplier $2^{22}$. GMP independently reproduces every one. FLINT polynomial multipoint evaluation independently reproduces eleven.
2. All 29 cofactors now also have both progression products through $2^{26}h$ for $h=T/2$. This stage covers 2,919,235,555 terms. The first 15 cofactors are in `seven-products-26.json` and the other 14 are in `seven-more-products-26.json`. Every prime hit is one of the five earlier proven primes. After stripping them the 58 product residues are coprime to the corresponding residual integers.
3. The 603-digit cofactor at true period 10,206 is prime. Its complete 95-node certificate and the independent verification proof are in `L5103-PRIME.md`, `L5103-PRIMO3.json`, and `check-PRIMO-L5103.mjs`. This replaces the residual quota of 52 possible factors by a single actual characteristic.
4. Conditioning on the excluded residue at 13 yields a survivor floor of 1,198,001 among 2,286,144 even-input base lifts, and 1,264,001 odd-input lifts. `SEVEN-CONDITIONED-CORE.md` documents the exact search. Every previously certified infinite tail is retained in the corresponding row.

Run `node --max-old-space-size=512 check-seven-prime-conductors.mjs` from this directory. It verifies the lower and higher progression products, all 95 primality nodes, the exact core counts, and the final rational margins.
