# Arithmetic coverage for seven, eight and nine distinct prime divisors

For each of the three support sizes below, the numerical divisor-coverage search verifies every odd primitive abundant multiple of 3 below 10^21. The registered targets are the H2, H3 and H4 children of `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1`. Fang's published computation establishes the full 10^21 bound (arXiv:2207.12906). These certificates specialize the Apache-2.0 divisor-coverage algorithm formalized by brandontomlin2, original commit `994f22da26ff8949fd8ab884a9defdceecd88a3e`. They are numerical witnesses toward the registered formal steps.

| Distinct primes | Exponents of 3 | Disjoint rows | Recursive nodes | Final-prime tests |
| --- | --- | ---: | ---: | ---: |
| 7 | 1–31 | 175 | 11,865,557 | 11,205,879 |
| 8 | 1–28 | 203 | 32,275,788 | 28,315,299 |
| 9 | 1–25 | 170 | 13,491,650 | 3,392,002 |

The second-prime intervals are [5,7), [7,9), [9,13), [13,17), and [17,10^21). Certain single-prime intervals are split by the exponent of their fixed prime. For a prefix 3^e p^a and k−2 remaining primes, the product of the first k−2 odd integers beginning at p+2 bounds the remaining factor from below. This removes all exponents above each certified list. The exponent range for 3 itself uses the product of the first k−1 actual primes strictly above 3.

Run `node verify.cjs` in this directory. The verifier executes every literal row with the unchanged arithmetic algorithm, using only the subset-sum window K recorded with each row. It checks the search counts, consumes every interval or its exact exponent partition once, and tests each omitted infinite exponent tail. All 548 rows pass without a special-purpose final-prime fallback. The file, type and participant priority of each registered Lean step must be reconciled separately before an original signed filing.
