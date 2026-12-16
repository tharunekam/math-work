# Cardinality at the optimal Type I width

At maximum width 11,845, explicit Type I banks cover all 136,896 masked inputs above one and through 10¹⁷ using 462 families. On that full interval the lower bound is 419. For the original 135,506-input interval above 10¹⁵ the lower bound is 417.

| Eligible inputs | Count | Verified lower bound | Constructed upper bound |
| --- | ---: | ---: | ---: |
| All masked nonunits through 10¹⁷ | 136,896 | 419 | 462 |
| Masked integers in the registered interval | 135,506 | 417 | 462 |
| Masked primes through 10¹⁷ | 31,500 | 257 | 276 |
| Masked primes in the registered interval | 31,153 | 252 | 276 |

Each lower bound follows by weighting eligible inputs and exhaustively bounding the weight captured by a single family at the permitted width. For the full interval the total is 483,627, and each admissible family captures at most 1,157. For the registered interval a separate certificate totals 521,249 with cap 1,253. In each case the sum exceeds the cumulative capacity of one fewer family by one unit. The prime-only certificate has total 81,409 and cap 318, with weight 79,994 in the registered interval.

The verifier enumerates all possible widths 5w for 1 ≤ w ≤ 2,369, all divisors a of w and all factors f of 5aw+1. For each proposed upper bound triple it checks the ordered three positive Egyptian denominators, the equation and weighted divisor conditions on every input assigned to it.

Every input receives an arithmetic primality or compositeness certificate. The 31,500 primes have complete factorizations of p−1 and Lucas witnesses of order p−1. For every one of the 105,396 composites the strong probable-prime test to base two yields a witness of compositeness. The replay regenerates these certificates directly from the accepted finite mask and checks every factor multiplicity. The greatest primitive-root witness used is 173.

```sh
node verify-bounds.mjs "$PROOF" certificates.json > replay.json
cmp replay.json bounds.json
```

The accepted input is the exact canonical Lean blob `4ad8376080b3ef3fe8676209c38dd35a551238f7`. The 13 additional Lean modules on the worker branch derive the two all-integer lower bounds from grouped kernel checks of 2,369 widths. The stronger upper construction assigns every residual input a verified family from the 462-element bank. The native outcomes are recorded separately from the independent exact-integer replay.
