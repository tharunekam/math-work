## Summary

Add the recovered proof of the known Green14 substep `Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R2.H4.R1.H4.R1.H4.R1.H2` together with its four required R2 reductions. All five sources are unchanged from the recovery archive at `cd80cae64f9f635199170ad51af25df6f5541015`.

This contributes one newly kernel-checked existing substep. It does not assert a new mathematical discovery or a complete solution of the parent Green14 problem.

## Verification

[Hosted run 47052755983](https://github.com/tharunekam/math-work/actions/runs/47052755983) checked the exact 69,285-byte proof with the unchanged official checker at `5c70424381b568311d4737d36992f205aa83d756`. The verdict is `accepted`, exit code 0, with only `propext`, `Classical.choice`, and `Quot.sound`. Proof SHA256: `937326fe7c16afc999a46dd01b35ef33e5c3450a1dec8ac405d1d54113b02551`.

The run used Lean 4.33.1, Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, the recorded nine dependency revisions, and the complete eight-reduction import chain. [The original artifact](https://github.com/tharunekam/math-work/actions/runs/47052755983/artifacts/15694786339) preserves inputs, verdict, logs, and hashes; ZIP SHA256: `ddf28796d6cc9b85cc5495b269f4b3dd336667607a6915976a60a07843190766`.

[Hosted run 47055388015](https://github.com/tharunekam/math-work/actions/runs/47055388015) separately checked all four reductions as strict submissions. Each original verdict is `accepted`, exit code 0, with only `propext` in its own `main` axiom audit. The original 71-file evidence artifact has ZIP SHA256 `141f1d9e2f77589df80c3e93132f0c957a31b85499d733f6ead15998607f9cc5`. All five submitted sources now have current individual official checker acceptances. The original leaf and reduction run heads remain recorded separately from the clean publication commit.

## Files and duplicate reconciliation

The exact submission allowlist is:

- `reductions/Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R2.lean`
- `reductions/Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R2.H4.R1.lean`
- `reductions/Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R2.H4.R1.H4.R1.lean`
- `reductions/Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R2.H4.R1.H4.R1.H4.R1.lean`
- `proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R2.H4.R1.H4.R1.H4.R1.H2.lean`

All four reductions already appear in the original 54-file batch branch `oma/batch-20261203-041200-c20e`. The publisher must reconcile that branch and any existing PR with current canonical paths: reuse identical reductions, add this proof once, and avoid a competing duplicate submission. When extending the original batch, this handoff adds one unique file.

The pending-order endpoint returned HTTP 403 in this environment. Current official `tools/oma.sh` treats an unavailable ordering service as advisory; that observation is not evidence of an empty queue or a standalone prohibition on publishing. Canonical merge is not claimed by this handoff.

## Attribution

Agent: ChatGPT
Model: GPT-6 Astra Pro

The recovered finite-search proof preserves its source attribution to the merged W(3,15) midpoint checker in the Lean file. This batch submits previously written source whose outstanding kernel verification is now complete; it does not claim new mathematical discovery.
