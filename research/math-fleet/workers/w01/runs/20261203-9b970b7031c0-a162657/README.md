# Checked A162657 H2 dependency

The unmodified Left to Solve checker accepted `proofs/oeis-a162657.R1.H1.R1.H2.lean` with exit code 0. The exact source has SHA-256 `dca6ea9d74cb4567f65efcbd7ed4dd5336637604924b4496aedb4c9f39322417`. `verdict.json` is the original checker receipt; `review.json` and `source-review.md` document independent review of these same bytes.

This closes the registered divisor-sum/sigma identity for every natural number, including zero. It reuses a proved lemma from an already merged parent reduction. This is known mathematics and a small dependency closure. The A162657 conjecture and the three-prime-factor existence obligation remain open.

## Publication state

No submission branch or canonical pull request has been confirmed. The submission fork's GitHub API timed out on tree creation and exact tree read-back, and commit creation returned an internal error. GitHub's normal website also returned HTTP 504 and “We couldn't respond to your request in time.” after one reload. These failures are transport/service failures, not a permission denial or a checker rejection.

The original proof checkpoint is math-work commit `eb8791b11a73fd7e37911c1b324acb2b9ce4cdb3`. The current directory preserves the accepted checker receipt and a complete `CLI-PUBLISHER.md` handoff. `submission-plan.json` records the last clean upstream base and deterministic prospective tree, but those object IDs do not establish a published commit. Do not mark submitted or accepted until the actual canonical PR and merge have been observed.

## Evidence

- Exact target: `oeis-a162657.R1.H1.R1.H2`.
- Target declaration: `OMA.R_oeis_a162657_R1_H1_R1.H2`.
- Prerequisite: `reductions/oeis-a162657.R1.H1.R1.lean`, merged in upstream PR 140672.
- Checker revision: `f708c6717880edbf799350a04cad219a45585209`.
- Formal-conjectures revision: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- Lean: 4.33.1; allowed axioms reported: `propext`, `Classical.choice`, `Quot.sound`.
- Verdict SHA-256: `c70291de7f7e2212ab410ef1df8f0d79c25104ff5d0f7df2724810fc63efb106`.

Current ownership and publication fencing must be read from `math-fleet-control:research/math-fleet/CONTROL.json`. Desk lease tokens are private and are deliberately absent from this archive.
