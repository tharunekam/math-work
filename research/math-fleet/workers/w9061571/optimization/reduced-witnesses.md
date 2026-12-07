# Sparse totient witnesses through one million

For every integer from 2 through 1,000,000, count the positive values of `z` for which there is a nonnegative `x` and a retained positive `y` with

```
x^4 + y * totient(y) + z * (z+1) / 2 = n.
```

The 353 retained values in `reduced-witnesses.json` give at least one such value everywhere. They give two distinct values of `z` everywhere outside the 15 registered exceptions and the three explicit same-`z` cases 3, 5 and 480. Their 10,661 distinct base sums replace the 15,422 base sums in the original 510-row finite certificate. The companion file uses 366 values of `y`, all at most 827, and 11,154 base sums.

The cutoff 827 is sharp for this certificate with exactly these exceptions. The evaluator exhausts the fourth powers and computes each totient by the Euclidean algorithm. At `n = 768180`, the only triple with `y ≤ 826` is `(15,101,1189)`. Including `y = 827` gives `(0,827,412)`, `(10,827,387)` and `(15,827,262)`. The independent bitset replay verifies the upper bound on the entire interval.

Replay the stored rows with either command.

```sh
node reduced-witnesses.cjs reduced-witnesses.json
node reduced-witnesses.cjs reduced-witnesses-cap827.json
```

To regenerate the lists, run `node select-reduced-witnesses.cjs 2000` or `node select-reduced-witnesses.cjs 827`. The selector counts coverage of distinct triangular indices and then removes redundant rows. The separate checker recomputes every retained totient by direct gcd and verifies the complete interval using binary shifts and masks.

These are independent ordinary finite computations. The registered Lean submission at this checkpoint uses its previous pinned source and has a separate stock-check record.
