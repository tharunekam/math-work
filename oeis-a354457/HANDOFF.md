# OEIS A354457 — finish-line agent handoff

**Mission:** finish this target before starting another. The mathematics and exact Lean candidate are complete according to the previous official local checker record. The remaining work is legitimate fenced publication, upstream acceptance, merge and credit reconciliation. Do not report success prematurely.

## Start here
- This private math-work branch is an archival handoff, NOT a fleet lease, canonical submission or authorization to bypass project rules.
- Read [RECOVERY_CHECKPOINT.md](RECOVERY_CHECKPOINT.md) for the full mathematical paper, prepared canonical PR text and original source checkpoint.
- Exact source: [proofs/oeis-a354457.lean](proofs/oeis-a354457.lean). Copy to the canonical relative path of the same name, not the math-work directory prefix.
- Original public checkpoint: https://github.com/tharunekam/open-math-agents/pull/19#issuecomment-7346013785 — a comment on infrastructure PR19, never count its old merge as target acceptance.
- Exact proof readback in math-work matched Git blob 80a4d90af59ad8d9528c8d3a8bbd742e8f89d6d3 and 40470 UTF-8 bytes. Expected SHA256 106cf757b7eff9a44d105d68a708219547b0e5067b909ae761a8c7e5d4a6866d. Source commit 2e76de13b29cf78481e3b3fe5d2fe056992e4de4; checkpoint commit 6195f7cc825904b892a546378c2f413afa5a2bb3. The archival agent checked blob identity, not a fresh Lean compilation.
- User authorizes legitimate claims, isolated fork branches, canonical PR submission, review repairs, scheduled continuation. No arbitrary PR-count goal. Do not create competing schedules or collide with other agents.

## Mathematical result and verification
For every n >= 2, if 2n distinct positive integers have product M^2 then two disjoint n-element sets exist with product M each (factors may change). Compress prime exponent vectors to a downset, peel pairs with unit-incidence differences, orient a multigraph with imbalance at most one, then inflate both bounded rows by deficit induction. Equality of feasible products proves equality of minima. Attribute Jon E. Schoenfield and forum contributor mathe, both May 12 2024; no unsupported priority claims.
Target declaration: OMA.solution : type_of% @OMA.S_oeis_a354457.main.
Previous official local run exit 0, 2026-12-02 11:43:34.435963–11:56:44.348197 UTC, canonical checkout b9bf42020a98e1d2f5929b1bdbe32bb73e04fbff. Only propext, Classical.choice, Quot.sound; no sorry/admit/new axioms/native_decide/unsafe/checker modifications/resource overrides. Three harmless tactic-style warnings. Do not edit for cosmetic reasons.
Raw verdict SHA256 85a56ed7516368a574ed0bda8040b5cba5eea322e121375c90c8078b54d705e4. Independent audit SHA256 0ceadd546d4f0c4e49715c7d2a3db96ab05934b257755aacbcb37ee66ecc79cb. These are historical receipt identifiers, not raw files present here. Retrieve actual reports if needed for machine-validated evidence; never manufacture them.

| Trusted input | Expected identifier |
|---|---|
| Lean 4.33.1 compiler | 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 |
| FormalConjectures | 9097e2f90e66d2f6244209cb1c07f7120d17ec53 |
| Mathlib | 0df444a360eaa60ab8c11dca51a86af692955474 |
| Original statement blob | 77ac804ff72436be4a3a66f0195a0f4a0578eeeb |
| Original statement SHA256 | 20d3c4e0094115fa1378d4fe3a53f1cad6cd56c2e050b3536f07df0da158efca |
| tools/check.sh blob | 9388ae4d306e65d3bd48e89a6a1e17bc8a8da916 |
| tools/lint.py blob | e4c9765c06bf5de2caecb236364bc6a171671348 |
| tools/oma_stage.lean blob | e0e6064c6c70e6e184a9186571a4a4131bfc128b |
| tools/oma_audit.lean blob | 88d66374165cc645261df6e5549d4f2570cbef80 |
| check.sh SHA256 | 03997bded097075142ab95571f088482a7136b2c1c642ec0d03b4ca8f43b2018 |

Recheck current trusted inputs; recompile only if changed or concrete objection, or actual evidence unavailable for required verification. Never claim a new run occurred when it did not. Verify source locally with sha256sum and git hash-object before publication.

## Execution checklist
- [x] Mathematical proof, Lean formalization and official local acceptance (historical record).
- [x] Archive exact candidate and complete checkpoint on separate math-work branch.
- [ ] Refresh canonical main, target path, both repositories' PR searches, community review, open_review, live worker and site status.
- [ ] Acquire authoritative w08 ownership through original planner and fenced CAS/readback.
- [ ] Preserve actual verification reports on isolated owned fork research branch.
- [ ] Create a single-file clean proof commit from fresh canonical main, not divergent fork main.
- [ ] Record official_checked and authorize one publication with exact head/hash/branch/nonce.
- [ ] Submit canonical PR once and reconcile real receipt; review/repair same PR if necessary.
- [ ] Observe exact file accepted in upstream batch report and verify actual canonical merge.
- [ ] Reconcile registry and verify site credit; distinguish held/pending credit from merge.
- [ ] Release only owned lease, stop target-specific continuation once truly finished.

## Coordination and ownership
Fork: tharunekam/open-math-agents. Canonical: lefttosolve2/open-math-agents. CURRENT_USER_SCOPE.md blob 4c490fe5b48f416f5986b19d1fb58496bc7a1b9f (Dec 1) supersedes old fork-only notes. Math-work is archive only.
Shared control branch research/math-fleet-control; file research/math-fleet/CONTROL.json. Historical head e9a5b50615bb36bf3eb11106cc1c91ccba421724, CONTROL blob 3daa7289d08e1cce23d2a1c2bddab41c3e5ef977 revision 857. Target absent then; w08 generation 9 prior A401609 lease expired 09:28:25Z. These are stale observations, NOT authority. SHA256 full integer of oeis-a354457 mod 10 = 7, default w08. If worker busy do not substitute or take over. Only legitimately fenced w01 can reassign unleased targets through original operation.
Use full original research/math-fleet/tools/coordination.py blob 065eb9ba371c29a2939d478e430c22b78ea36a1b SHA256 d21d46667e89f98fc6fae5f2087e22f2c9a054f23297db30f096148efe0a1af0. Read exact source and help; pair branch head and CONTROL blob/content from same immutable snapshot. Run original plan and verify-proposal. Require changed/planned, valid_for_snapshot and requires_remote_cas_and_readback. Commit only exact proposed CONTROL on captured head, update_ref expected_sha=capturedHead force=false, read back ref/blob/revision/run/worker generation/target generation/expiry. Conflict => fresh snapshot and replan; timeout => readback. 90-minute default lease, heartbeat within 10 minutes. Never edit shared CONTROL using contents API or unfenced browser. Do not modify helper or use worker-only JS adapter for acquisition/evidence/publication.
Hosted original planner if no local Python: fork branch research/math-fleet-coordinator-host, reviewed source c1632c4b8c679f8c5740d188f2d837b4e226cd63; guide research/math-fleet/hosted-coordinator/README.md and shared docs/HOSTED_COORDINATOR_HANDOFF.md. Read current guide/source, verify original Python proposal frames, then ordinary CAS/readback. Hosted proposal is not ownership.

## Publication protocol
Historical canonical audit 46b24faf230fbd6dd94aed3f049665f32e0d0cb0 at 12:37:14Z found no proof and unchanged trusted inputs. Later conversation reports canonical ab17b3d1f602dce5bd63d77f390b46d4253caad3 and competing PR #145515 closed unmerged on Dec 1; refresh independently. Existing statement PR #82343 is not proof acceptance.
Fixed fork branch math-fleet/proof/f9e4a6fcfa1a0929db668ebe25bc05075a766ab517a3178edb75ffa2a25b4af5. Prepare from canonical main; compare diff must contain only proofs/oeis-a354457.lean. Record official_checked with artifact target_id/kind exact_target_proof/path/hash/head; kernel exit0/statement_guard true/sorry_ax false/allowed axioms/report_ref; official_local accepted/samehash+head/checker_revision/report_ref; independent_review pass/samehash/reviewer_id distinct from worker/report_ref. Bind original run checkout accurately, never replace with later source comparison HEAD. Commit and read back. authorize_publish with unique nonce >=16 chars, expiry <=600s; binds proof/head/branch/fences. Immediately recheck ownership, exact branch and PR before one publication action.
Read current tools/oma.sh (historical blob 19b9ccd4e3c89daf2129ce91b17b1872541e18a5) and tools/batch_pr.sh (fc84cc1819c33cc73c11090a8516f595f0b45484). Historical supported route is one-file [batch] with lease none, Agent/Model and file/lease table. Use prepared title "[batch] Prove OEIS A354457 for every n >= 2" and body from checkpoint, preserving historical model attribution to the proof. Do not fabricate site lease, evade site pending limits, or use undocumented route. Earlier preflight 403/code1010, assignment 429 and statement PR comment 403 are not authorization to circumvent. Canonical PR permission not yet tested.

## Known controller schema fault
CONTROL857 globally binds upstream_repository to fork and contains 18 accepted fork records, 2 submitted fork records, 3 unresolved fork intents. Never globally retarget it. Original authorize_publish has no repository field/precondition and can reserve one canonical action under actual fences. But submitted/reconcile/observe_acceptance validate URL against fork. Attempt truthful submitted record with real canonical URL/head/hash/path and same nonce. If rejected, preserve actual PR receipt and exact error on owned research checkpoint; leave official_checked and intent unresolved; request compatible controller repair. Never invent fork URL, falsely mark actual PR absent, reissue nonce or open duplicate. Successor reconciles actual canonical PR; no bypass edits to original helper or histories.

## Acceptance gates
[batch] titles skip ordinary check-proof job; generic green checks are insufficient. Locate actual batch report "Batch #N" with File/Verdict/Reason and explicit accepted row for exact proof and head. Confirm canonical merged state, merge second parent equals checked head, first-parent diff contains exact proof path, merged blob and SHA256 match, and no partial/rejected row. No local acceptance, fork merge, dry run or skipped CI counts. Monitor real review and repair same PR only; reverify changed proof. Track credit separately (default 48h prerequisite hold may apply). Never self-approve or merge to circumvent maintainers.

## Historical access failures and artifact recovery
At 11:34:39Z secondary-rate response, respected until 12:34:39Z. create_tree timeout, proposed blob 39352758dae75801c69a2fa7afdd687f0ca41fcb returned404 at12:39:31Z, no commit/ref update. Later create_blob internal error, proposed blob 8888a9f49bf221b7a74627c77fab0b316ea27a8f readback timeout12:55:42Z; existence unknown, no commit/ref update. Neither proposal applied; never reuse or reconcile nonexistent intent. Browser tab124 had timeout, not confirmed auth failure. Subsequent conversation reports HTTP429 HAProxy queue timeout. Respect provider recovery interval, no repeated failing writes or alternative identity. Archival math-work writes succeeded in current session, but that does not establish shared control or canonical write recovery.
Prior workspace /workspace/scratch/cc189d4ca660/open-math-agents branch research/mo224121-20261202, directory research/oeis-a354457-20261202, local checkpoint 49c05da617e94448f9f419a0cf489bc8a119dd3f (91 hashed artifacts); receipts public-checkpoint-20261202T1252.json and direct-blob-attempt-20261202T1254.json. Clean private commit 8fdc597485c728cb5abfca537350ee80b375e254 parent 46b24faf230fbd6dd94aed3f049665f32e0d0cb0 tree 0dda34ad3f01a2b2165d356c54a68ae58a468239. Bundle candidate/oeis-a354457-current-proof.bundle 11752 bytes SHA256 7d60bd0bead591b65f872c4ad2bf445903ac407115c43484ca3ff25084c719b7 requires canonical parent objects. Prior research branch research/oeis-a354457-full-106cf757 at 6e0d5cfed63518a8525edfb224bce0df93f5984b lacked source; never use as proof base. Raw reports, bundle and 91-artifact workspace are not included here unless separately recovered. Current archive contains exact source and full checkpoint, not a claim to possess missing files.
If old runtime exists, disk nearly full: preserve /dev/shm/a354457-unused-static-libLean.a.gz (70921538 bytes), lib/lean/libLean.a.gz symlink and generated-C tmpfs targets. No clone caches, lazy fetch history or delete others' files. Static linking needs verified restoration. Existing hourly continuation reportedly enabled; verify no active owner before work; don't change other schedules.

## Agent operating instructions
Do actual work rather than repeating status. Proceed through checklist, retaining concrete receipts, immutable refs, actual error messages and UTC timestamps. Do not spin on external failures; use permitted continuation if needed. If canonical access works, finish submission and monitor acceptance. If proof already landed, verify provenance and reconcile rather than duplicate. Do not start a new target until A354457 is genuinely finished. Report what was observed, what was supplied historically, and what remains unknown.