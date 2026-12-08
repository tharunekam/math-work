# An odd-divisor lower bound at dyadic level 24

For each d in `{1, 5, 7}`, every odd divisor greater than one of `53^(2^24 d) + 1` exceeds **13,421,772,800,000,001**.

Let p be an odd prime divisor. Modulo p, the element `53^d` has its `2^24`-th power equal to −1. Its order divides `2^25` and does not divide `2^24`, so it equals `2^25`. Fermat's little theorem gives `p = 1 + 2^25 j` for a positive integer j. This also bounds every nontrivial odd divisor, since each has an odd prime divisor.

The [initial interval](../fermat-indices/scan-1-350000.txt) and the [subsequent intervals](../README.md) cover all `1 ≤ j ≤ 200,000,000`. The two checks below independently cover `200,000,000 < j ≤ 400,000,000`. Across the disjoint first four intervals and the new interval, the complete sieve examined 22,153,401 distinct primes. No prime in that progression divides any of the three numbers.

* The [existing sieve](../search.cpp) removes composite candidates using every prime up to the square root of the largest candidate and checks residues with 128-bit intermediate products. The new interval contains 10,857,765 primes. [Command, compiler, source digest and output](progression.json).
* The independent [GMP program](check_gmp.cpp) only sieves by odd primes at most 10,000. All possible prime divisors in this interval survive. It computes all three powers directly for each of 24,352,940 surviving integers, including composites. Its 73,058,820 exact modular powers yielded zero hits. [Output](gmp-result.txt).

From this directory, reproduce the independent calculation with

```sh
g++ -O3 -Wall -Wextra -Werror -std=c++17 check_gmp.cpp -lgmp -o check_gmp
./check_gmp 200000001 400000000
```

This is a finite arithmetic result. Whether the pure, fivefold and sevenfold multipliers yield an obstruction to unitary perfection at this level remains open.
