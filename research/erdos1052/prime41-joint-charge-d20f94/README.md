# Exact minimum for the repeated-41 two-sector budget

Under the original `JointSectorBudget.Admissible` and `Ambient` hypotheses, any list of at least two sectors has total 41-exponent at least **2,064,744**. Two distinct sectors attain equality. The previous lower bound was **2,063,620**. Under the original disjointness, binary budget, gap, and residue hypotheses, the minimum admissible value of **a** is **11,061,978**. The previous bound was **11,055,954**.

## Why the bound improves

The existing joint Euler inequality implies that any family below the new cutoff would have exactly two rows, both with five in the numerator. Write `v` for their total 41-exponent, and `B,r` for their total numerator and denominator binary exponents. The individual charge inequalities and the common upper bound force the exact equality

```text
17771 v + 15402 + 3317 B = 3317 r.
```

The coefficient of `v` has inverse 2794 modulo 3317. Therefore `v ≡ 1570 (mod 3317)`. The first integer in this class at or above 2,063,620 is 2,064,744. The checked bracket `2^11061973 < 41^2064744 < 2^11061974` gives the least possible binary budget `b = 11061974`. Combining `b + 2 ≤ a` and `a ≡ 2 (mod 4)` gives the stated cutoff on `a`.

## Witnesses

| Sector | Factor of five | Numerator shift | 41-exponent | Denominator shift | Ordinary factor |
| --- | ---: | ---: | ---: | ---: | ---: |
| First | 1 | 0 | 1,029,055 | 5,513,218 | 35,748 / 35,747 |
| Second | 1 | 0 | 1,035,689 | 5,548,760 | 36,998 / 36,997 |

The ordinary factors have the form (p + 1)/p for the distinct primes 35,747 and 36,997. The two primality proofs establish the complete positive-divisor characterization. Lean checks each row's positivity and inequalities and the original shared Euler-product bound. Together the rows attain `D = 2064744`, `b = 11061974`, and `a = 11061978`. The witness establishes sharpness in this precise sector model. A solution of the parent number-theoretic problem would also need the underlying multiplicative and support constraints.

## Replay

Install the official Lean 4.33.1 release and run `bash replay.sh` in this directory. The script compiles the dependency closure and invokes the independent kernel checker. The three new proof files are `Prime41JointChargeCongruence.lean`, `Prime41JointChargeAttained.lean`, and `Prime41JointBinaryAttained.lean`. The first provides the universal bounds, the second provides the rows, and the third proves the binary bracket and simultaneous attainment. The `receipts` directory records successful strict compiler and kernel runs. The numerical bracket has no axiom dependencies. The strengthened prime-factor existence proofs use `propext` and `Quot.sound`. The two lower-bound theorems use `propext`, `Classical.choice`, and `Quot.sound`.

The six earlier dependency blobs are pinned in `dependency-blobs.txt`. The shared problem commit for the new universal bounds is ac809115bc5f48140e494f0adf53bf5cffa35784. Session `sess-20261208-2247-d20f94`.

The [sharp signed primitive bounds](primitive-minima.md) give the three-row and seven-row instances, their matching prime witnesses and their replay receipts.
