# Reproducing the finite matching helper check

The completed check is [run 47251206068](https://github.com/tharunekam/math-work/actions/runs/47251206068), attempt 1, job 144767084230, on source commit `c1d6cb5194b1edb8b0090d14748cccecc0cb0c8e`. All four module compilations and all nine named theorem audits passed. `receipt.json` preserves the exact runtime verdict bytes; `VERIFICATION_MANIFEST.json` binds the source and evidence files.

The workflow is `.github/workflows/w08-forced-zero-lean-check.yml` in `tharunekam/math-work`. Its checked SHA-256 is `e2ede5491ccec25d17cb253f4808c814e968bb8d478bff8f701388dac540b20f`. It runs on changes to the Lean sources or workflow on the existing `codex/3dc47d81/wastlund-forced-zero-support` branch. The job has read-only contents permission and does not retain checkout credentials.

The source directory is `research/math-fleet/workers/w08/runs/20261204T0015Z-forced-zero-support-3dc47d81/lean/`. The modules are `ShiftAverage`, `ForcedZeroMatching`, `RegisteredCostBridge`, and `ForcedZeroOptimal`, in that dependency order. The original registered statement's unsolved `main` stub is outside their import graph.

Before compilation, the workflow verifies each source SHA-256, the Lean 4.33.1 release archive digest and compiler commit, the Formal Conjectures checkout, the Lake manifest digest, Mathlib commit and every manifest dependency revision. The precise pins appear in the workflow, receipt and receipt review.

Compilation runs in a fresh directory. Each named theorem is then audited separately by importing its compiled module and running `#print axioms` with its fully qualified declaration name. The workflow requires exit zero for each compilation and audit, exact recognition of the theorem in Lean's actual output, and an axiom set contained in `propext`, `Classical.choice`, `Quot.sound`. All nine actual outputs contain exactly those three axioms.

The upload preserves sources, compiler and audit logs, audit sources, the dependency manifest and a machine-readable receipt. The job also prints the exact receipt bytes in base64 and their SHA-256. Recovery requires the single actual timestamped `HELPER_RECEIPT_BASE64:` line, rather than the echoed script, and equality to the printed `HELPER_RECEIPT_SHA256:`. Two independent reviewers performed that recovery and comparison for this run.

Earlier failed runs and their concrete diagnostics are preserved under `checks/`. The successful run establishes the finite deterministic estimate, its sharpness and the registered-cost bridge. The analytic support note and full zero-free conjecture retain their separately stated proof status.
