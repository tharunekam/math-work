# Continuing Erdős 66

The registered problem asks whether one set A of nonnegative integers has ordered counts r_A(n)∼c log n at every sufficiently large integer, for some c>0. The research below supplies partial results. The upstream path is proofs/Erdos66.erdos_66.lean. A full root proof and official checker receipt are still outstanding.

## Strongest integer result

Read almost-quadratic-windows.md. For every c>0 a single set has uniformly logarithmic counts at every integer in successive intervals [U_j,V_j], where V_j∼U_j²/(4(log U_j)^5) and the next interval starts at (2+o(1))V_j. The same set has bounded additive error on every fixed shorter power interval up to U_j^(2−δ). The dense interval inserted at each stage forces a spike in the subsequent excluded sums. The original all-integers problem remains open. dense-seed-power-windows.md gives the finite-stage counting argument and the constraints of this approach.

## Finite cyclic and product constructions

Read controlled-spacing.md and subpower-integer-windows.md. Given c>0 and any fixed h(x)≥1 with h(x)=o(log x), one set S attains the ratio c uniformly for every integer in each of the intervals [X_j,X_j exp(h(X_j))], where X_j tends to infinity. The starts satisfy log X_{j+1}/log X_j→2. The intervals are selected during construction. Uniformity in the unprotected gaps remains open. The proof uses mixed radix to split each count between two consecutive quotient targets, both with a common asymptotic. The ordinary proof has been checked independently. No Lean theorem in this branch claims its analytic conclusion.

For the finite ingredient read tagged-parabolas.md, cyclic-and-integer-windows.md, all-cyclic-moduli.md, and finite-construction-precedents.md. For every F(m)→∞ with F(m)≤m, every sufficiently large cyclic group admits a set with ordered count (1+o(1))F(m) uniformly over its elements. The sets may differ between moduli. The baseline construction adapts the parabola method of Cilleruelo, Ruzsa and Vinuesa. The sign argument uses the classical Weil bound.

Another single-set construction is in coded-shifts.md and exceptional-exponent.md. It gives bounded additive error around 2 log₂ n outside a set of exponent 1/2 and the matching all-integer lower bound, but has an infinite normalized limsup. fluctuation-frequency.md proves that repairing only this sparse exceptional set cannot produce a root solution with the same leading constant.

## Remaining mathematical step

The most direct unresolved issue is compatibility between adjacent scales. Freezing a finite prefix preserves old counts. The mixed pairs between the prefix and the new elements contribute at leading order on the next doubling interval. Both the modular theorem and the separated windows permit independent choices at later scales. Neither provides uniform control of that mixed term. The existing registered R1 reduction by @Iraeeee already uses compactness for finite rounding. A standalone fixed-band equivalence appears in formal/core/OrderedCompactness.lean. It suffices to establish finite feasibility at all horizons with the same sublogarithmic band. dyadic-search.md and finite-row-cuts.md give explicit obstructions to extending finite prefixes that pass their initial tests.

## Reproduction

The formal modules and individual receipts are in formal/core. Lean is 4.33.1 (819816b2e0a3bf405af45ae5c7af2491d8f5bee6), with Mathlib pinned at 0df444a360eaa60ab8c11dca51a86af692955474 and formal-conjectures at 9097e2f90e66d2f6244209cb1c07f7120d17ec53. Compile MixedShiftBijection and PrefixCompactness to .olean first when checking their dependents. PairCount uses the specified Mathlib modules. Numeric replays from this directory:

```shell
python verify_coded.py
python verify_digital.py
python verify_prefixes.py
python verify_parabolas.py
python verify_cyclic_windows.py
python verify_all_moduli.py
python verify_dense_seed.py
node verify_row_cuts.js
```

Use verification.json and the individual formal/core/receipts files for the scope of the kernel checks. The main asymptotic results are presented as ordinary mathematical proofs. There is no upstream filing for this root.
