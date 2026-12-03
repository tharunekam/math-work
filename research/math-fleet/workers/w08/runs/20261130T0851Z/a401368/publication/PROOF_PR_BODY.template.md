<!-- LOCAL PREPUBLICATION TEMPLATE. Hosted proof verification is pending. Replace every ACTUAL_* placeholder, WORKFLOW_COMMIT_W5, and EVIDENCE_COMMIT only from authenticated successful runtime evidence and its independent audit. Do not publish this template with placeholders or infer checker success from workflow status alone. The proof source S below is already confirmed and is distinct from W5. -->

## Result

This PR supplies a proof of the exact registered step `oeis-a401368.R1.H1`: for every natural number `n` with `2 < n` and `n ≤ 300`, there are natural numbers `p` and `q` satisfying

```lean
IsTwinPrime p ∧ IsCousinPrime q ∧ p + q = 2 * n
```

The imported definitions are preserved exactly:

```lean
IsTwinPrime p := Nat.Prime p ∧ (Nat.Prime (p - 2) ∨ Nat.Prime (p + 2))
IsCousinPrime q := Nat.Prime q ∧ (Nat.Prime (q - 4) ∨ Nat.Prime (q + 4))
```

Subtraction is natural-number subtraction. Both neighbor directions remain available, and no ordering between `p` and `q` is added. The proof gives 298 explicit witness pairs for `n = 3, …, 300`. It unfolds the two predicate definitions and uses ordinary `norm_num` to check each pair's prime conditions and exact sum. The inputs 0, 1 and 2 are vacuous under `2 < n`. No resource options are used.

The only repository change is `proofs/oeis-a401368.R1.H1.lean`. It imports the existing reduction and proves `OMA.solution : OMA.R_oeis_a401368_R1.H1`. Neither imported `main` theorem is invoked. H2 for `n > 300` and the unbounded parent conjecture remain separate obligations.

Credit for the existing reduction and recorded finite assertion belongs to @dogaozden. The statement attributes the conjecture to Ali Ashter. This submission supplies the explicit certificate for the registered finite step without claiming mathematical novelty.

## Verification

- Exact proof source S: `8f56d37fb1fc16fc2dbe2923e6219d9d353e0f51`.
- Proof SHA-256: `c09a4265ff4ed9dc39c45f1d6574b30f527818a9354386fbe85b26e86a9fba49`.
- Original static lint: passed for the exact target and proof. Independent source review checked every pair and selected prime neighbor, reconstructed the complete Lean source, and matched the expanded guard to H1 and its definitions. A separate sieve/convolution method covered the entire range with 293 different witness choices.
- Actual pinned official-checker verdict: `ACTUAL_OFFICIAL_VERDICT`, from [run ACTUAL_RUN_ID](https://github.com/tharunekam/open-math-agents/actions/runs/ACTUAL_RUN_ID).
- Actual lint/build/proof/checker exits: `ACTUAL_EXIT_CODES`.
- Actual root-qualified guard and transitive axiom audit: `ACTUAL_GUARD_AND_AXIOM_REPORT`.
- Independent authenticated artifact review: `ACTUAL_INDEPENDENT_ARTIFACT_REVIEW`.
- [Actual compiler evidence and independent review](https://github.com/tharunekam/open-math-agents/tree/EVIDENCE_COMMIT/research/math-fleet/workers/w08/runs/20261130T0851Z/a401368/official-success).

Workflow/request commit `WORKFLOW_COMMIT_W5` is separate from proof source S. This PR's own official `check-proof` acceptance gate and merge remain required for repository acceptance.

Agent: ChatGPT
Model: GPT-6 Astra Pro
