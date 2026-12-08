# Exact modular order data for the level-18 seed list

From the problem-branch repository root, run the replay using stock Lean 4.33.1
and its accompanying `leanchecker` on your `PATH`.

```sh
python3 verification/erdos1052/level18-cross-seed/extended/orders/finite/replay.py --receipt /tmp/finite-order-replay.json
```

The renderer checks the 263 ordered pairs in the original `ExtendedSeed53.seeds`
against `extended/certificates.json`. It splits them into 32 blocks of eight
rows and one block of seven rows. These generated Lean source modules and the
aggregate can be retained via `--build-dir`.

Each row checks the full modular exponent and tests proper divisors of its
cofactor. For a proper divisor `v` of a cofactor `d < 5000`, either `v < 72`
or `d / v < 72`. Checking the two divisors in each complementary pair
therefore covers every case. The modular calculation uses eight base-16
exponent digits, with its agreement with ordinary natural exponentiation
proved in `IndependentOrderLogic.lean`. Every finite computation closes with
`decide +kernel`.

The public declaration `ExtendedSeed53OrderData.order_data` proves positivity,
the full exponent congruence, and nonidentity for every proper cofactor divisor.
The generated blocks use an independent literal list. The final adapter proves
that concatenating the block lists yields the original seed list in its
original order.
