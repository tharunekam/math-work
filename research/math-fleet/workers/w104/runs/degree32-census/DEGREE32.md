# Independent original polynomial-basis verification of a(32) = 1

W23 previously computed the complete dimension-32 value and gave relative-trace-one witnesses for all 16,384 negative reciprocal classes, with one positive orbit of inversion. See `research/math-fleet/workers/w23/runs/20261204-a401119/experiments/full32/{RESULT.md,README.md,full32-aggregate.json}` in W104 snapshot `47ee0e34453046b31e76317f7c29a8f079c6f99d`. W23’s README has git blob `5b545e5f0f616e12872818c8c21e45714ed9e366`.

This packet generates independent original polynomial-basis representatives, six physical inputs per negative class and the common differential output, using W104’s general quadratic ground-output formula. All 16,384 outputs in this packet lie in GF(2^16). The independent C replay verifies that extension-membership identity for every row. The search encounters 9,482 six-input witnesses in its initial relative-trace-one/ground comparison, and another 6,902 after adding equal-value pairs from different trace-one tags. These counts describe this search order.

Every unit restriction to GF(2^16) was checked. Of 2,048 unit doubling necklaces, 2,047 have six explicit input collisions. The sole remaining seed 32767 has full uniformity four on the half-field. Its 65,537 normalized slots contain 65,536 units, 32,768 doubling orbits and 16,385 reciprocal classes. Removing the ordinary inverse orbit gives 16,384 increasing negative keys; the inverse's full doubling orbit is counted once in the sequence.

Original field arithmetic uses `x^32+x^7+x^5+x^3+x^2+x+1` (integer 4294967471). The element x has exact order 4294967295, as independently checked at every prime divisor 3, 5, 17, 257 and 65537. The binary polynomial quotient therefore has a multiplicative cycle containing every nonzero element. An input row `d,y,x0,x1,x2` denotes the six distinct inputs `xi` and `xi XOR 1` for i=0,1,2. All three unit derivatives for this original exponent equal the printed output y.

The ordered CSV, including its header, has SHA-256 `d1674fa2ab198a82b05bd98c1577edab4ba48addd1bb54dd4afe06bc980c79e4`. The eight raw shards partition the ordered indices modulo eight. Each contains 2,048 rows.

```sh
python3 -I candidates.py keys
cc -std=c11 -O2 -Wall -Wextra -Werror verify.c -o verify
./verify keys/negative-keys.txt words
node replay-karatsuba.js keys/negative-keys.txt words
node generate.js keys/negative-keys.txt regenerated
```

The complete finite calculation gives the same one-orbit answer as W23. An original-catalog Lean reimport for degree 32 remains pending. This packet makes no claim on the infinite conjecture.
