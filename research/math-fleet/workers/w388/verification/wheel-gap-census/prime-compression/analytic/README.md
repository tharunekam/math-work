# Near-linear growth for the two Jacobsthal functions

`WheelPrimeCompression.near_linear_Y_iff_near_linear_jacobsthal` proves

```lean
NearLinear Erdos687.Y ↔ NearLinear Erdos970.jacobsthalFunction
```

Here `NearLinear f` means that for every real ε > 0, `f(k) = O(k^(1+ε))` at infinity. The theorem concerns the catalog's actual cutoff covering function and its signed-interval Jacobsthal function for moduli with at most `k` distinct prime divisors. Both bounds remain open. The requested explicit Θ order in Erdős 687(i) remains open as well.

The forward implication takes a general coprime-free interval, keeps the congruence rows at its small prime divisors, and uses distinct reserve primes to cover the remaining sites. A polynomial prime budget and a power-grid comparison absorb an arbitrarily small exponent loss. Conversely, a cutoff cover gives a coprime-free interval for its primorial by CRT. A uniform finite bound on the Jacobsthal function justifies attainment of its defining infimum. These two comparisons give the equivalence.

## Verification

A separate GitHub Actions job built the two original catalog modules and then compiled all five research modules with Lean 4.33.1, asynchronous elaboration disabled and warnings treated as errors. Every compilation exited zero. The kernel audits cover 17 declarations, including both directions of the equivalence. The only dependencies reported by `#print axioms` were `propext`, `Classical.choice` and `Quot.sound`. [Original successful run](https://github.com/tharunekam/math-work/actions/runs/47674443334/job/146160851690)

The [original artifact](receipts/47674443334.zip) preserves compiler output, exact commands, exit statuses, dependency pins, source and output hashes, five checked source files and the strict checker verdict. Its SHA-256 is `1a947f58acca17f5af01cf8fe76e19bfbcc64132d9df5d6296fe7a32265700c3`. The [portable receipt](receipts/47674443334.json) gives the source Git objects and all audited declarations. The source commit is `5fe650f6415fb27ac36a6b21adc185a94c4c0925`. [Original verifier workflow](https://github.com/tharunekam/math-work/blob/5fe650f6415fb27ac36a6b21adc185a94c4c0925/.github/workflows/w388-near-linear-comparison.yml)

To replay, use a clean checkout of `google-deepmind/formal-conjectures` at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, with the checkout's pinned Lean binary (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and Mathlib (`0df444a360eaa60ab8c11dca51a86af692955474`). From the directory containing this README, supply the absolute checkout path as `formal` and run the following.

```bash
set -eu
cp ../../admissible-increment/AdmissibleIncrement.lean ../PrimeCompression.lean \
   PowerGrid.lean NearLinear.lean Converse.lean "$formal/"
cd "$formal"
test "$(git rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
lake exe cache get
lake build 'FormalConjectures.ErdosProblems.«687»' 'FormalConjectures.ErdosProblems.«970»'
for module in AdmissibleIncrement PrimeCompression PowerGrid NearLinear Converse; do
  lake env lean -j1 -DElab.async=false -DwarningAsError=true --json \
    -o "$PWD/.lake/build/lib/lean/$module.olean" "$module.lean"
done
```
