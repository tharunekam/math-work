# Exact audit of the original unbounded hypotheses on the next nine decimal shards

Between $10^{17}$ (exclusive) and $10^{18}$ (inclusive), exactly 1,236,464 integers satisfy the base progression and all 25 original masks. Two independent CRT wheels with periods 25,612,133 and 32,151,401 produce the same sorted index list in every shard. Every one of these integers has a concrete contradiction to at least one original input assumption for R2.H2. No Egyptian-fraction solver participates in this computation.

| First literal assumption contradicted | Denominators |
|---|---:|
| Nontrivial small factor of the proposed prime | 436,431 |
| Wrong divisor class in $(p+4)/5$ | 161,553 |
| Wrong divisor class in $(p+9)/10$ | 286,351 |
| Wrong divisor class in $(p+14)/15$ | 169,916 |
| Divisor congruent to 4 mod 5 in $p+1$ | 50,837 |
| Divisor congruent to 4 mod 5 in $p+5$ | 37,037 |
| Divisor congruent to 4 mod 5 in $p^2+5$ | 24,736 |
| Nested witness, $s≤40$, search factor $t≤3500$ | 68,822 |
| Additional nested witness | 781 |
| Remaining | 0 |

The small-prime cutoff is 2,000. For every rejection the program verifies exact divisibility and the predicate contradicted with arbitrary-precision integer arithmetic. The nested witness is a pair of positive integers $s,d$ with $d\mid sp+1$ and either $5s\mid d+1$ or $5s\mid p+d$. The search factor is $d$ itself or its complementary divisor $(sp+1)/d$. The maximum observed $s$ and search factor across the last 781 are 89 and 49,759. The JSON provides each of the 781 witnesses. The program reconstructs and checks all 1,236,464 exclusions directly from the original source. The result is a reproducible finite computation. A pointwise proof above $10^{18}$ remains open.

Run `node nested-original-audit.mjs <path-to-registered-R2.lean>`. The program authenticates the exact upstream Git blob. Its JSON output matches nested-original-audit.json. The prover for the separately registered finite child uses its stronger all-mask statement with different assumptions.

For the unbounded problem, NestedArithmetic.lean turns the nested condition into either of two affine congruences. NestedPrimeObstruction.lean proves that for every bound B and every progression 1 modulo D, there are arbitrarily large primes for which each nested witness s,d and its complementary divisor t satisfy both s*d>B and s*t>B. The proof chooses primes congruent to 1 modulo D times five times B factorial. At residue 1, a bounded direct divisor would require d dividing s+1 and 5s dividing d+1. A bounded complementary divisor would require 5st dividing s+t+1. Both are impossible for positive parameters. Taking D equal to the common modulus of the registered masks preserves their acceptance. The statement makes no assumption that every original nonperiodic input holds at these primes.
