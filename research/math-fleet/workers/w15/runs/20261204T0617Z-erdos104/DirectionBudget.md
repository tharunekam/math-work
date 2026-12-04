# Radial-direction incidence budget

Source attribution: Left to Solve, Erdős 104, site note 759244, as identified in the fleet research audit.

For finite sets of points `P`, centers `C`, and displacement vectors `D` in an additive group, form the incidence set

`I = {(c,p) : c ∈ C, p ∈ P, p - c ∈ D}`.

The map `(c,p) ↦ (p,p-c)` sends `I` into `P × D`. It is injective: the first coordinate determines `p`, and cancellation in the second coordinate then determines `c`. Consequently,

`∑ c ∈ C, #{p ∈ P : p-c ∈ D} ≤ |P| |D|`.

If each center has at least `k` such incidences, the left side is at least `k|C|`. This yields the requested budget, including `3|C| ≤ |P||D|` when `k=3`.

## Formal declarations

- `W15DirectionBudget.radial_incidence_sum_le`: the full incidence-sum bound.
- `W15DirectionBudget.radial_direction_budget`: the arbitrary `k` consequence.
- `W15DirectionBudget.three_mul_card_le_point_direction_budget`: the `k=3` specialization.

The statements require only `AddGroup` and decidable equality. In a real Euclidean plane these instances are available, with classical decidable equality when needed. The code imports the group API, finite products, and ordered finite sums.

## Scope

`D` is a finite set of displacement vectors. For unit circles these are unit radial vectors. The estimate is conditional on each counted center contributing at least `k` incidences using that same `D`. It does not establish that an arbitrary configuration admits a small global `D`; that remains a separate research requirement. This helper is not a solution of the full Erdős problem and is not an upstream leaf claim.

The current verification state is recorded in `receipts/direction-budget.receipt.json`. Only a receipt with `passed: true`, exit status zero, unchanged source digest, and the complete standard-axiom audit certifies the final source. Failed attempts are preserved under distinct attempt filenames.

## Completed verification

The final direct Lean run passed with exit status zero and no compiler warnings or errors. All three declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`. The checked source SHA-256 is `1c9a325df7e8e4169fdcaba07d80f2193a7ca8e8ae4691686f16dee6ea0883a7`. The source digest was unchanged across the run.

Compiler: `Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)`. Formal-conjectures pin: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; Mathlib pin: `0df444a360eaa60ab8c11dca51a86af692955474`. The full command, environment, original stdout/stderr, and axiom reports are in the direction-budget receipts. Total lock-wait plus compile time was 848.25 seconds. This is a checked research helper; the official upstream submission checker was not run.
