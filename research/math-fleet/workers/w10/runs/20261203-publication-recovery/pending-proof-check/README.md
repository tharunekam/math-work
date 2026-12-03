# Independent check of one recovered Green14 leaf

This packet submits no pull request and changes no mathematical source. It prepares one bounded official-checker replay of the existing recovered file:

`proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R2.H4.R1.H4.R1.H4.R1.H2.lean`

The exact source has **69,285 bytes** and SHA256 `937326fe7c16afc999a46dd01b35ef33e5c3450a1dec8ac405d1d54113b02551`. The archive records its kernel result as pending. The unchanged current static linter passes its exact step identity. No kernel result is claimed by this preparation packet.

## Source and prerequisite identity

The original recovery archive is `tharunekam/math-work` commit `cd80cae64f9f635199170ad51af25df6f5541015`, directory `verification/oma-recovery-20261203/followup/green14/`. `inputs/archive-manifest.json` preserves its manifest; `inputs/archive-selection.json` binds the five selected original files and four accepted prerequisite receipts. All selected archive bytes and receipt hashes were checked before copying.

The theorem imports four recovered R2 reductions. They in turn import four canonical R1 reductions from `lefttosolve2/open-math-agents` commit `5c70424381b568311d4737d36992f205aa83d756`, terminating in `FormalConjectures.GreensOpenProblems.«14»`. The full nine-file inventory is in `request.json`; canonical provenance is in `inputs/canonical-inventory.json`.

The four R2 reductions have prior accepted checker receipts, preserved under `inputs/prior-receipts/`. They are absent from the pinned canonical tree. Therefore this is verification **against the explicitly archived prerequisite chain**, not proof that this leaf is already registered upstream. The filename-derived target determines worker w10; the Lean declaration spelling is not used for sharding.

## Bounded execution

`.github/workflows/w10-recovery-check.yml` runs only on a push to `research/math-fleet/w10` changing this request, its inputs, driver, or workflow. It checks out the exact trigger commit, uses read-only repository permissions, one serial concurrency group, and a 75-minute job limit. No workflow is enabled in the submission fork.

The workflow uses the current unmodified official `tools/check.sh` and its linter, staging code, axiom auditor and policy files from the pinned canonical commit. All eleven consumed checker/policy files are bound to their Git blobs; actual SHA256 values are recorded before and after execution. The checker runs with its ordinary filesystem staging and only `OMA_FC` set. No checker flags, statement weakening, extra axioms, or substitution of the Git-only staging mode are used.

An exclusive filesystem lock covers Mathlib cache acquisition, dependency inspection, imported-module builds and the single official proof check. Lean is pinned to `leanprover/lean4:v4.33.1`, with its reported compiler identity checked. Formal Conjectures is pinned to `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; all nine installed package commits, including Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, must match the preserved dependency lock before and after checking.

The unchanged archived elan installation script is verified against SHA256 `a620ff1641616222c8d37c54845492004bb84d6877cdbc944dd65c1aa685bf53` before execution. **Installer limitation:** that script downloads the current official elan manager binary. The manager binary itself is not pinned; its actual version and installation logs are preserved. The Lean release, compiler identity and all mathematical dependency revisions are pinned and checked separately.

The driver requires the one fixed target, original proof hash, four fixed archived reduction hashes, exact canonical ancestors, unchanged trusted checker files, exact lint metadata, successful original checker exit, original accepted verdict, and the permitted axiom report. It preserves the original stdout, stderr, verdict, invocation records, source files, dependency records and final digests. A checker rejection and an infrastructure fault are reported separately. The official checker itself limits the log embedded in its verdict; the driver does not alter that behavior or manufacture a fuller compiler log.

## Publication remains separate

The pending-file/ownership lookup returned HTTP403 in the coordinating session. Eligibility is consequently **unconfirmed**. Even a successful independent replay does not authorize a new upstream PR, assert canonical registration, close the full Green14 problem, or establish a canonical merge. The recovered R2 prerequisite chain requires its own clean publication and registration process.

## Local validation

`static-lint.json` is the actual unmodified current linter output for this exact source and staged prerequisite chain. `test_verify.py` exercises source/target substitution, changed ancestors, missing inputs, omitted checker policy, byte corruption, and false or forbidden-axiom acceptance. Its synthetic verdicts are test fixtures only. Run these checks with `python3 -B test_verify.py`; they do not execute Lean or provide a kernel verdict.

The first hosted execution must be inspected at its exact triggering commit. Preserve its artifact and actual `result.json` before recording any accepted leaf or handing the source to the publisher.
