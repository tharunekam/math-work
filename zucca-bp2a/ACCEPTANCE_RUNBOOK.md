# Zucca BP2a: acceptance checklist

Target: `zucca-break-paste-dominoes-4x8` | Worker: `w10`

**Status at this checkpoint: unclaimed, unsolved, unsubmitted.** Do not mark a gate complete without evidence. Preserve this checklist with the original research checkpoint. A scheduled run is a continuation, not proof or ownership.

## 1. Source and prize

- [x] Identify the exact 16-piece, 4-by-8 challenge, distinct from the author's other puzzles.
- [x] Audit all 16 affine maps and their handedness against the source drawings.
- [x] Preserve the source checkpoint; SHA-256 `d78d68ab6cfdb1b46be9214aa2009c84f5bcab6a1b8d29edfac25225728a8387`.
- [x] Restore into a private temporary directory and independently verify all 30 manifest payloads (this run).
- [ ] Confirm current prize availability and whether a negative resolution qualifies; do not contact the sponsor without explicit authorization to send a message.

## 2. Ownership (hard prerequisite to target proof search)

- [ ] After applicable server/fleet backoff, read the exact current authenticated control branch head.
- [ ] Materialize current `CURRENT_USER_SCOPE.md`, `OPERATING_PROTOCOL.md`, original `coordination.py`, and `research/math-fleet/CONTROL.json` at that immutable head. Verify raw registry bytes against the Git blob SHA, not a reformatted JSON approximation.
- [ ] Refresh competing claims, equivalent targets, worker w10 lease, and all-state PR searches in the two authorized repositories. The historical registry snapshot is not ownership.
- [ ] Run the original planner and verify-proposal against fresh bytes; check that no other worker or target changes.
- [ ] Publish the proposed commit with branch-head CAS (`expected_sha`, `force=false`), then independently read back ref, registry blob, run ID and both fencing generations.
- [ ] Maintain ownership/heartbeat at required intervals. Stop proof development if ownership is lost. Never force past another worker's changes.

Evidence to record: source head, exact registry blob SHA and SHA-256, planner/verification receipts, acquisition commit, worker and target fencing generations, lease deadline.

## 3. Runtime (may be restored alongside ownership prerequisites)

- [ ] Establish a durable private work directory in the authorized persistent environment. A local temporary directory is not durable.
- [ ] Restore the pinned Lean compiler, formal-conjectures and Mathlib checkout; refresh current upstream pins before use.
- [ ] Confirm the runtime lock exists and the correct shared/exclusive lock mode is used. Run a read-only version check and verify the unmodified checker is available.

Evidence: runtime/compiler version, commit pins, worktree path, lock and checker paths. Previously recorded runtime is absent from the present container; official release host and GitHub DNS resolution failed. No new runtime install was possible.

## 4. Complete mathematical result (after verified ownership)

- [ ] Define the exact fracture-frame model, including handedness and complementary regions; do not replace the pieces with bare triangles.
- [ ] Separate construction search, geometric/invariant analysis and formalization obligations. Use only actually available concurrency.
- [ ] Prefer a rotations-only positive witness with full complementary fracture matches, avoiding ambiguities about flipping and a unique analytic fracture curve.
- [ ] If pursuing impossibility, prove the reduction to any searched finite model complete for the original geometry, including allowed arbitrary motions, whole fractures and partial straight-edge contacts/T-junctions.
- [ ] Obtain a complete proof or explicit placement list; verify identity use, containment, disjoint interiors, full coverage and original-source fidelity.
- [ ] Conduct independent adversarial review of the exact result. A grid-only UNSAT, incomplete invariant, or computational exit code is not sufficient.

Evidence: source-faithful statement, proof or full witness, exact validation receipts, independent review findings and resolved objections.

## 5. Formal proof

- [ ] Establish the exact Lean theorem and any necessary encoding-soundness/completeness lemmas.
- [ ] Use permitted kernel-checked proof terms and certificate validators. No `sorry`, `admit`, extra axioms, `native_decide`, `decide +native`, default `bv_decide` or `bv_check` under the recorded trust policy.
- [ ] Audit transitive axioms and the exact theorem type; run the official unmodified checker with the current pins and permitted proof-file policy.
- [ ] Reproduce verification from clean inputs, including all embedded witness/certificate data.

Evidence: Lean source SHA-256, theorem type, compiler/dependency pins, transitive axiom audit, official checker and clean replay receipts.

## 6. Registration, submission and acceptance

- [ ] Refresh the canonical proposal and submission rules. Establish source precision before proposing this unlisted problem.
- [ ] Submit the permitted proposal file and pass its format checker. Obtain genuine independent approvals, no outstanding objection, and the required review period; no self-approval or invented registered identifier.
- [ ] Complete the registered faithful Lean statement and proof under current requirements. Follow fleet publication authorization and valid submission limits.
- [ ] Commit the verified result to the authorized isolated branch, open the legitimate canonical PR, and record actual PR number, URL and exact head SHA.
- [ ] Resolve genuine reviewer/CI findings and reverify changed proof bytes.
- [ ] Confirm actual upstream merged state, merge SHA and original-problem acceptance. A fork merge, an open PR, or a registered statement is not an accepted solution.
- [ ] Separately confirm sponsor recognition/payment eligibility, without asserting an award that has not been received or confirmed.

Evidence: registration and statement references, independent approvals, canonical PR and exact head, CI/verification logs, merge SHA, accepted status, separate sponsor evidence.

## 7. Closeout

- [ ] Archive final proof/witness, review, verification, publication and acceptance receipts in the authorized workspace.
- [ ] Release this worker's own claim through the original planner and verified CAS; leave other workers intact.
- [ ] Select the next genuinely unoccupied prize target and repeat the gates. Do not duplicate other sessions or create duplicate continuations.

## Current recovery boundary

- Verified locally: archive and all 30 payloads; private temporary extraction successful.
- Unverified: fresh authenticated ownership, persistent runtime, mathematical solution, Lean proof, registration, PR and merge.
- Previous authenticated access returned HTTP 429. Respect the current continuation's backoff and do not dispatch concurrent requests to evade limits.
- Existing hourly continuation `Advance Zucca prize puzzle` was confirmed enabled; it is the sole continuation for this exact target. Keep it, rather than creating a second timer. Run the checklist from the first unfulfilled prerequisite, and suppress unchanged blocker reports.
- Progress means a new confirmed gate, a meaningful mathematical result, a verification receipt, or genuine external acceptance—not repeated source audits or status memos.
