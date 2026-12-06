# Three exceptional periods are 7-smooth

Every finite modular cover of the admissible Fibonacci shifts with exactly three exceptional characteristics has only 2,3,5,7 as prime divisors of those three normalized periods. The preceding centered-trace and prime-support proof already eliminated all q≥13. The following exact finite calculation eliminates 11. The regular background can still involve arbitrary coordinate primes.

On an even-index phase s=2h+12i, t=2g+12j, the regular 11-primary tower includes every characteristic of normalized period 11^j or 2·11^j. At j=2, the only possible true periods are 242,484,726 and 1452. For each T form G_T=gcd(F_T,F_(T+1)−1). Repeatedly remove its common factors with G_(T/r) for each distinct prime divisor r of T. The remaining integer has precisely the prime support of exact true period T. The primitive integers factor completely as follows.

| T | Distinct exact prime factors | Maximum hits on a 121² fixed-phase grid, in the same order |
|---:|---|---|
| 242 | 97420733208491869044199 | 6 |
| 484 | 97415813466381445596089 | 6 |
| 726 | 9439, 2435731, 363397849, 1135879408779734256195614761 | 12, 4, 4, 2 |
| 1452 | 9490559604335963796081847699035385001836615801 | 3 |

The replay proves every listed integer prime by the full-factor n−1 criterion recursively, with 46 nodes. It verifies equality of each factor product with the corresponding raw primitive integer, checks the state at the asserted T and at every prime-divisor quotient, and computes all 36 phase histograms by exact integer Fibonacci recurrence. At j=2 the total upper charge is at most 37/14641. It was formerly bounded by 1332106657622541816317/2^72. Replacing just this term in the full upper bound, and subtracting a further 1/500 for the high tail, gives **S₁₁>0.458799** on every phase. Even the quadratic-only bound 14/121 at j=2 gives S₁₁>0.345624.

If eleven occurs in an exceptional order, choose the other coordinates to avoid all exceptional characteristics omitting eleven. There are at most two such characteristics. On an eleven-by-eleven coset grid, the centered-trace calculation bounds a single row by 14 hits; in fact the only characteristic attaining over 12 is 23, whose Fibonacci state returns after 48 and whose period is therefore prime to eleven. The refined regular survivor bound exceeds 42/121, so even three times the larger 14-hit bound falls short. Partition primary coordinates of order 11^j into order-eleven cosets to obtain the same bound at higher exponents. This contradicts coverage and completes the claim.

To reproduce the complete arithmetic run node three-exception-eleven.mjs with doubled-prime-power-towers.json and three-exception-centered-traces.json in the current directory. The output is three-exception-eleven.json. Rank's independent primitive-cofactor extract for all four second- and third-layer periods is e47668ab2e8a50e53fe1fbd1e948c4e3c97cace5. The original assertion of a prime residual at every input remains open.
