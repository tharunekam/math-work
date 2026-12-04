# W08 auxiliary Lean check

## W08 checker

The workspace has no executable Lean, Lake or Elan and no located Lean 4.33.1 archive or compiled Mathlib. The template uses the pinned environment from the successful MO503885 run. The check applies to the named W08 helper declarations. The original Wästlund analyticity conjecture and the upstream project each have separate acceptance evidence.

The existing PR 61 support branch is `codex/3dc47d81/wastlund-forced-zero-support` in `tharunekam/math-work`, last seen at `77a1393aacca607b5dc193e9cc64591ed5565528`. On that branch, the workflow location is `.github/workflows/w08-forced-zero-lean-check.yml`, and its source directory is `research/math-fleet/workers/w08/runs/20261204T0015Z-forced-zero-support-3dc47d81/lean/`. The workflow runs on the exact push commit. It first checks every reviewed source hash, then checks Lean's official release archive, compiler commit, Formal Conjectures commit, Lake manifest hash and all Mathlib dependency commits. A fresh working directory contains only the pinned source modules and the compiled dependencies from earlier entries in the module list.

Each isolated audit imports its compiled module and issues one `#print axioms` command with a fully qualified declaration name. The workflow requires Lean exit code zero for the module compilation and the audit. It validates the declaration name in Lean's actual output and limits its transitive axioms to `propext`, `Classical.choice` and `Quot.sound`. The job uses a read-only contents token and disables persisted checkout credentials. It uploads source bytes, compiler and audit logs, audit source, pinned environment details and a machine-readable receipt. Successful checks also emit the receipt's exact bytes in base64 and their SHA-256.

The workflow pins the three files in dependency order. `ShiftAverage.lean` supplies the two translation identities, `ForcedZeroMatching.lean` supplies the bound, and `ForcedZeroOptimal.lean` supplies a board attaining it. Seven named theorem audits cover the public results in these files.

After the shared GitHub stop is lifted by the coordinator, the authorized publisher can commit the reviewed source files with the workflow to the isolated branch. Record the actual push commit, run URL/attempt, job status and output receipt. If Lean reports a diagnostic, preserve it with the exact input hash and rerun with revised source and pins. If a run fails before writing a receipt, the uploaded diagnostics identify the step that stopped. When the artifact download is unavailable, the receipt can be recovered by decoding the single literal output line beginning with `HELPER_RECEIPT_BASE64:` from the run log, stripping any log timestamp first, and comparing with its `HELPER_RECEIPT_SHA256:` line.

