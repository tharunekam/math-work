# Complete modulus-19 factor profiles

Let $n=(p+19)/20$. If a registered candidate has no bounded positive weighted divisor witness, every positive divisor of $n$ obeys its corresponding modulus-19 row. Up to factors congruent to 1, all the prime factors of $n$ are then cubic residues 7 and 11, or their complete multiset of residues is one of 41 patterns.

| $p$ modulo 19 | Number of non-cubic multisets | Attainable multisets, with repetition |
|---:|---:|---|
| 1 | 17 | (2,2,2,5,10); (2,2,2,10,10,10); (2,2,2,12); (2,2,5); (2,2,10,10); (2,4,5,10); (2,4,10,10,10); (2,4,12); (2,10); (4,5); (4,10,10); (5,8,10); (7,12,12); (8,8,11); (8,8,12,12); (8,10,10,10); (8,12) |
| 2 | 9 | (2); (2,2,2,5); (2,2,2,10,10); (2,2,10); (2,4,5); (2,4,10,10); (4,10); (5,8); (8,10,10) |
| 7 | 0 | Every factor is cubic |
| 8 | 3 | (2,2,2); (2,4); (8) |
| 10 | 9 | (2,2,5,10); (2,2,10,10,10); (2,2,12); (2,5); (2,10,10); (4,5,10); (4,10,10,10); (4,12); (10) |
| 11 | 0 | Every factor is cubic |
| 12 | 3 | (5,10); (10,10,10); (12) |

The first row has exactly two mixed cases involving both a nonidentity cubic residue and a non-cubic residue, namely $(7,12,12)$ and $(8,8,11)$. Once the product has two nonidentity cubic factors, its subproducts realize all three cube roots. Multiplying that set by any non-cubic residue produces a forbidden divisor in the first row.

ExactRowCore.lean labels residues by distinct auxiliary primes, so the product of those labels encodes all multiplicities. It tracks the product residue and a set of realized subproducts. Of the 2,755 finite transitions, 2,348 exhibit a forbidden divisor and 407 retain an allowed state. The proof covers lists of arbitrary length by induction. ExactRowProfiles.lean applies this fact to the actual prime factorization in the registered problem. The numerical verifier independently decodes the Lean source, checks every transition, and exhibits a positive integer whose complete list of divisors satisfies the row for each of the 41 finite patterns. The examples range up to 10,195,249. Their purpose is sharpness of the divisor-row classification.

The exact registered fixed-offset condition excludes three of the 41 row patterns. The mixed pair criterion eliminates (7,12,12), (8,8,11) and (8,8,12,12), since 8² is 7 modulo 19. The strengthened theorem registered_prime_factor_profiles_strong leaves 38 finite non-cubic possibilities or a wholly cubic factorization. Its finite endpoints produce actual incomparable divisors for the three removed signatures.
