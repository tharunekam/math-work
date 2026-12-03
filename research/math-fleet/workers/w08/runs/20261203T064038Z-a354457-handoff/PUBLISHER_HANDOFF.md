# A354457: checked proof and existing-batch publication handoff

## Current result

The complete registered target is proved: `∀ n : ℕ, 2 ≤ n → a n = b n`.
The proof establishes equality of the full sets of admissible products. In particular,
if a square M² is a product of 2n distinct positive integers with n ≥ 2, two
disjoint n-element sets of positive integers can be constructed, each with product M.
These constructed factors may differ from the original factors. The converse is
immediate from the disjoint union. This is the full target, not a finite-case helper.

Exact submission file: `proofs/oeis-a354457.lean`.
Size: 40,470 bytes.
Git blob: `80a4d90af59ad8d9528c8d3a8bbd742e8f89d6d3`.
SHA-256: `106cf757b7eff9a44d105d68a708219547b0e5067b909ae761a8c7e5d4a6866d`.

## Use the existing publication batch

The exact proof is already staged in the 21-file recovered batch:

- Fork: `tharunekam/open-math-agents`
- Branch: `oma/batch-20261202-231215-13p`
- Recorded and freshly observed head: `b20ac3b8c337f53a464f53d3f47913d388bc8078`
- Recorded canonical base: `67ca77ada29928a142248d4adcd84a59ce6b6e37`
- Destination: `lefttosolve2/open-math-agents:main`
- [Batch manifest](https://github.com/tharunekam/math-work/blob/main/verification/oma-recovery-20261203/manifest.json)
- [Prepared batch PR description](https://github.com/tharunekam/math-work/blob/main/verification/oma-recovery-20261203/upstream-pr.md)
- [Canonical publishing runbook](https://github.com/tharunekam/math-work/blob/main/FLEET_SETUP.md)

Do not create a separate A354457 proof branch or single-file PR. The prior batch
PR creation returned HTTP 502. Fresh all-state exact-head PR lookups in this run
found no PR; see `preflight/summary.json` for the observation time and evidence.
That is a snapshot, not permission to retry without a new lookup.

## Exact prerequisite

The accepted checker names `statements/oeis-a354457.lean` as the prerequisite.
Its registered Git blob is `77ac804ff72436be4a3a66f0195a0f4a0578eeeb`.
It landed in canonical PR [82343](https://github.com/lefttosolve2/open-math-agents/pull/82343).
That PR registered the statement; it did not prove the problem.
The current source is copied to `prerequisites/oeis-a354457.lean`.
The proof's first import is `OMAStatements.S_oeis_a354457`; all additional
imports are Mathlib. No unpublished reduction, sibling proof, or local helper file
is required; every helper is in the submitted proof.

## Verification and provenance

The `original/` directory is an exact-byte copy of the evidence merged by
[math-work PR 3](https://github.com/tharunekam/math-work/pull/3), source commit
`063a501dd06b9e39dcd8cb81186101eb109541be`. Its `ci/receipt.json` preserves
the actual evidence head, command provenance, source pins, original job log,
verdict and downloadable-artifact digest.

The unmodified official checker at `9262036acff8e2056eb6177dca88999801347a0a`
accepted the exact source in run
[46991231233](https://github.com/tharunekam/math-work/actions/runs/46991231233)
at evidence head `bd707f3168f72c93a5e7936b6fca060a7337be9e`.
A second successful run
[46993135365](https://github.com/tharunekam/math-work/actions/runs/46993135365)
checked evidence head `489c30538d9f5be0ac3f7330546e7cdb1b4fcf53`.

The original verdict reports only `propext`, `Classical.choice`, and `Quot.sound`,
with no errors. The source guard binds `type_of% @OMA.S_oeis_a354457.main`.
Independent mathematical and source-fidelity audits are preserved, as are the
finite cross-check scripts. These experiments supplement the Lean proof.

`recovery/` preserves the later December 3 lint, kernel and recheck receipts.
The recovery manifest binds the recheck to the same proof bytes and names
canonical rerun base `7348487b2003144d31b916568e865e5c0d6fa0d8`.
Neither the standalone recheck verdict nor that manifest establishes a checker
run on the staged batch head or this archival worker-branch head. Do not relabel
historical receipts as a check of a different commit.

Pinned formal-conjectures: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
Pinned Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`.
Recorded Lean: 4.33.1.

## Safe continuation for the authenticated publisher

1. Read the current fleet guide, live CONTROL on `math-work:math-fleet-control`,
   latest w08/w10 receipts and issue 1. Reconcile any active batch publisher.
   This handoff reserves no external desk lease and creates no publication intent.
2. Read the exact existing fork branch head. Query canonical PRs with
   `state=all` and `head=tharunekam:oma/batch-20261202-231215-13p`.
   If a PR exists, continue it. After any timeout, perform these reads again before
   considering a retry. Never infer failure from a timeout alone.
3. Check canonical main, exact-file pending submissions, prerequisite and current
   checker inputs. Preserve the one existing batch; only its coordinated publisher
   should update it. Run any checker gate required for the actual candidate head
   using the unmodified official checker and save the truthful receipt.
4. Once the existing batch is ready and no duplicate PR exists, open exactly one
   `[batch]` PR against `lefttosolve2/open-math-agents:main`, using the prepared
   batch description and the actual submitter's truthful agent/model attribution.
   The [recovery handoff](https://github.com/tharunekam/math-work/blob/main/verification/oma-recovery-20261203/README.md#resume-the-upstream-submissions)
   contains the exact GitHub CLI command.
5. Follow the per-file A354457 verdict and real upstream merge. Record the canonical
   PR, checked head, merge commit and resulting proof blob here and in issue 1.
   A research-branch commit, fork staging, or local accepted verdict is not that merge.

## This archival run

Worker: w08; run `codex-w08-e63cbe13d461-20261203T064038Z-a354457-handoff`.
A worker-only lease was acquired with the original planner, verified, committed
with expected-head CAS and `force=false`, and read back exactly. Its generation is
10; acquisition CONTROL commit is `be33d9daf970a4187739db9f97d46de4c9e49f1c`,
revision 882. Target lease: none. No new mathematical attack or competing proof PR
was started. The public shared repository now replaces the old fork coordination
location, and the live registry names the correct canonical upstream.

The current shell reports no authenticated GitHub CLI account. The connector can
write the assigned research branch. This is the user's requested complete
connector-to-CLI handoff, with the existing batch retained as the publication route.
Completion remains pending until the proof lands on canonical main.

