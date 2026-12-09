# The first eleven denominators suffice through 10¹⁷

This census checks all 136,896 nonunit integers in the registered 25-mask progression. For every one, a denominator among the first **eleven** integers above `p/5` satisfies the full registered weighted-divisor condition. The first **fourteen** suffice when only its first alternative is allowed. Both uniform bounds are optimal.

Write `F = 5x − p`. The residues give `F = 4,9,14,…`. The two alternatives ask for positive divisors `a,b` of `x` with `F ∣ a+b` or `F ∣ a+p*b`, together with `5x ≤ 3p`.

| Allowed alternatives | Sharp gap | Denominators tested | Unique extremal p | Winning x | a | b |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| First | 69 | 14 | 1176517080549721 | 235303416109958 | 261461 | 899956078 |
| Either | 54 | 11 | 36210726270007381 | 7242145254001487 | 521 | 127027 |

The winning pair in the second row uses the first alternative. Every other input has an exhibited gap at most 64 for the first-only test and at most 49 when both are allowed. The earlier one-free-divisor calculation fixed `b=1` and had sharp gap 179.

## Witnesses and arithmetic

The normalized 5,588,973-byte CSV has SHA-256 `090b1bf3ddf08dd28ce794cbeb3abe50613da6fc18609c43d0da33557568242f`. Every row contains witnesses for both bounds. If `F ∣ a+b`, put `s=(a+b)/F`; the other denominators are `p(x/a)s` and `p(x/b)s`. If `F ∣ a+p*b`, put `s=(a+p*b)/F`; the other denominators are `p(x/a)s` and `(x/b)s`. For the exhibited choices, all denominators are distinct, `x` is the smallest, and each of the two decompositions per input satisfies the literal Egyptian identity.

For each sharpness claim, the JSON contains complete factorizations of the 13 or 10 smaller denominator candidates at the respective extremizer. A recursive Lucas-primality DAG has 124 distinct nodes. The independent verifier enumerates every ordered pair of positive divisors of each candidate and checks all eligible congruences. The two lower-bound proofs cover 2,496 and 2,804 divisor pairs. The optimum is for the registered weighted-divisor test on this finite census.

## Replay

```sh
python3 verify-weighted-windows.py sharp-offset.csv.gz weighted-window
node weighted-windows.mjs sharp-offset.csv.gz regenerated-weighted
python3 verify-weighted-windows.py sharp-offset.csv.gz regenerated-weighted
lean -DwarningAsError=true SharpWindow.lean
lean -DwarningAsError=true NestedWeightedFirst.lean
```

`SharpWindow.lean` checks the positive arithmetic at all three extremizers in the Lean kernel. `NestedWeightedFirst.lean` proves, for arbitrary natural inputs, that each first nested divisor certificate implies the bounded weighted-divisor conclusion. The finite coverage and sharpness results are independently replayed by the integer verifier. The recorded Lean version is the pinned 4.33.1.
