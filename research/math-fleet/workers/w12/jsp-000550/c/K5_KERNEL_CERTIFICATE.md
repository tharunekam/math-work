# Five-term interval LCMs through reduced denominator 10⁶⁰

The theorem `JSP550Verified.disjoint_five_denominator_60` proves that two disjoint five-term intervals have different LCMs whenever the ratio of their centers has reduced denominator at most 10⁶⁰. It uses the `Finset.lcmInterval` definition from Formal Conjectures. Write the intervals as `n+1,...,n+5` and `m+1,...,m+5` with `n+5 ≤ m`. The reduced denominator is `q = (n+3)/gcd(n+3,m+3)`.

The corollary `disjoint_five_of_early_center` permits every later start whenever the earlier center is at most 10⁶⁰.

## How the proof covers the search

1. `IntervalDefect` derives the seven possible consecutive-product ratios from equality of the original LCMs. The general identity factors the interval product into its LCM times a product of gcds with fixed offset LCMs.
2. `CenteredFiveBound` and `CollisionApproximation` show that the reduced fraction `p/q = (m+3)/(n+3)` approximates the corresponding irrational fifth root α from below with error less than 2/q². This holds for the smallest possible center, n+3 = 3.
3. Each root table verifies an enclosure `L/S < α < (L+1)/S`, with S = 10¹⁵⁰, by integer fifth powers. `DeterminantStrip` bounds the integer determinant on each denominator block. `DyadicCoverage` verifies the modular inverse and checks candidates on every required determinant line. The 200 adjacent blocks per root cover 1 ≤ q < 2²⁰⁰.
4. `CenteredFive` reduces a fixed direction to a quadratic in the square of the common scale. `ExactScaleList` proves that the integer discriminant and two signed square-root candidates cover every integral scale when the quadratic coefficient is nonzero. The finite checker verifies this nondegeneracy for every retained direction and coefficient pair. It tests each proposed scale against the polynomial and the separation condition.
5. The seven root certificates discharge `disjoint_of_covers` in `FiveDenominator60.lean`. Each closed Boolean evaluation uses `decide +kernel`. The tables for 3/2 and 4/3 use `DyadicSegments` to combine pieces of 25 consecutive blocks.

## Reproduction

The manifest gives the module order and SHA-256 hashes of sources and compiled local imports. The generator supplies integer hints. Lean checks the hints and derives the conclusion directly. The certificate uses the three standard Lean axioms printed for the final theorem.

From the research workspace root, run the clean replay sequentially with the pinned runtime.

```sh
python3 lane-20261204/c/replay_k5_certificate.py --source-dir lane-20261204/c --centered-five lane-20261204/root/lean/CenteredFive.lean --runner runtime-audit/run_lean.py --out /tmp/jsp550-k5-replay.json
```

When all Lean sources sit in one directory, point `--source-dir` there and omit `--centered-five`. Each file compiles under the shared runtime lock. The unrestricted case q > 10⁶⁰ and the original conjecture across all lengths remain open in this work.
