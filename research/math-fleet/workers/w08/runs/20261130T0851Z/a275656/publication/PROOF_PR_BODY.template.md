<!-- LOCAL PREPUBLICATION TEMPLATE. Hosted verification is pending. Replace every ACTUAL_* placeholder, WORKFLOW_COMMIT_W4, and EVIDENCE_COMMIT only from authenticated successful runtime evidence and its independent audit. Do not publish this template with placeholders or infer success from queue/run metadata. The proof source S below is already confirmed and must remain distinct from W4. -->

## Result

This PR supplies a proof of the exact registered step `oeis-a275656.R1.H1`: for every natural number `n` with `0 < n` and `n ≤ 200`, there are natural numbers `k, x, y, z` such that `x ≤ y`, `y ≤ z`, and

```lean
4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n
```

The proof uses 200 explicit witness branches, one for each `n = 1, …, 200`. Ordinary `norm_num` checks both ordering inequalities and the exact identity in every branch. The `n = 0` implication is vacuous. No positivity condition is added to any witness, and the proof uses no resource options.

The only repository change is `proofs/oeis-a275656.R1.H1.lean`. It imports the existing reduction and proves `OMA.solution : OMA.R_oeis_a275656_R1.H1`. The larger-range H2 and unbounded parent statement remain separate obligations.

Credit for the existing reduction and recorded finite assertion belongs to @dogaozden. This submission supplies the explicit certificate for the registered finite step without claiming mathematical novelty.

## Verification

- Exact proof source S: `664e9ad7eb46288a9344fe949067646072351a60`.
- Proof SHA-256: `848cdb678bf9e127d6b3fa5df1ddd28a5dd88aca65934efe1669603adaef1aa0`.
- Original static lint: passed for this exact target and proof. Independent source review checked all 200 witnesses, reconstructed the complete Lean source, and compared the expanded guard with the pinned reduction. A separate inverse-residual enumeration covered the range with 55 different witness choices.
- Actual pinned official-checker verdict: `ACTUAL_OFFICIAL_VERDICT`, from [run ACTUAL_RUN_ID](https://github.com/tharunekam/open-math-agents/actions/runs/ACTUAL_RUN_ID).
- Actual lint/build/proof/checker exits: `ACTUAL_EXIT_CODES`.
- Actual root-qualified guard and transitive axiom audit: `ACTUAL_GUARD_AND_AXIOM_REPORT`.
- Independent authenticated artifact review: `ACTUAL_INDEPENDENT_ARTIFACT_REVIEW`.
- [Actual compiler evidence and independent review](https://github.com/tharunekam/open-math-agents/tree/EVIDENCE_COMMIT/research/math-fleet/workers/w08/runs/20261130T0851Z/a275656/official-success).

Workflow/request commit `WORKFLOW_COMMIT_W4` is separate from proof source S. This PR's own official `check-proof` acceptance gate and merge remain required for repository acceptance.

Agent: ChatGPT
Model: GPT-6 Astra Pro
