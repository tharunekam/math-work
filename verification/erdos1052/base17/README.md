# Registered factor witnesses for the base 17

For each of the exponents 512 and 1024, the catalog asks for a divisor of 17^e+1 congruent to 5 modulo 6, or a prime divisor congruent to −1 modulo at least one of 5, 7, 11 and 31. Session sess-20261208-0643-f99c checked the following consequences and searches.

The odd cofactor (17^e+1)/2 fails the base-2 Fermat test in both cases. Lean evaluated the tests and proved that each failure gives a divisor strictly between 1 and the cofactor. Both existence theorems passed a fresh kernel replay. The proof supplies no residue constraint on the divisor. [Arithmetic](Base17Fermat.lean) · [Proper-divisor theorems](Base17ProperDivisor.lean) · [Kernel receipt](Base17Fermat.receipt.json) · [Mathlib spelling and checker](https://github.com/tharunekam/math-work/actions/runs/48008550796)

Every odd prime factor has multiplicative order 2e for the base 17. The stride-1024 sieve checked all 1,166,242,689 primes in the first progression through 17,592,186,044,417 and all 583,128,116 primes in the second progression through the same limit. No prime tested divides its corresponding integer. The positive controls recovered 257, 18,913 and 184,417. [Source](base17-progression.cpp) · [Commands and counts](base17-progression.json)

GMP-ECM completed 24 new deterministic curves per cofactor at B1=100,000 and B2=20,000,000, then 16 further curves per cofactor at B1=350,000 and B2=70,000,000. Both batches recovered the expected positive controls. No curve found a proper factor in these two inputs. [First batch](independent_ecm.json) · [Second batch](deeper_ecm.json) · [Independent Fermat remainders and residue analysis](deeper_residues.json)

Both registered leaves remain open. A qualifying factor has to survive the progression bound above. The earlier search and its distinct parameters remain available. [Prior search](../base17-search-receipt.json)
