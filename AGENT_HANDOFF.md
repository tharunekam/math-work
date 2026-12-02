# Agent handoff — OEIS A354457 | 2026-12-02

> **READ THIS FIRST.** This branch is an archival handoff in `tharunekam/math-work`. It does **not** grant a fleet lease, reserve a canonical submission, establish originality/priority, or mean a PR has merged. The owner explicitly authorizes legitimate ownership acquisition, a single clean canonical proof PR, review repairs and continuation. Finish **A354457 before starting any new mathematical target**.

## 0. Mission and completion criterion

Carry the fully developed proof of OEIS [A354457](https://oeis.org/A354457) to **actual upstream acceptance and merge** in [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents), with exact-blob evidence. Preserve the original trusted Lean statement and official checker, observe real ownership fences, avoid other agents' leases, and distinguish proof merge from any separate site credit or award.

Do not stop at a mathematical explanation, a local green checker, a comment, a fork archive commit, a PR draft, a generic green CI badge, or a stale PR URL. Conversely, **do not falsely claim a merged PR while an external service is blocked**. Take the next permitted action, capture precise receipts, and use the existing continuation task when needed.

The result already established by the provided proof: For every integer `n >= 2` and positive integer `M`, if `2n` **distinct** positive integers multiply to `M^2`, there exist two **disjoint n-element sets** of positive integers, each with product `M`. The two sets need not use the original factors. This implies equality of the two sets of admissible `M` and therefore the two minima in A354457. The method is (1) prime-exponent-vector downset compression, (2) balanced multigraph orientation after peeling unit-incidence pairs, (3) collision-free deficit inflation, and (4) factorization/decode back to positive integers. `n >= 2` is necessary: `1*4=2^2` fails for singleton sets.

**Do not assert worldwide first priority.** The PR credits Jon E. Schoenfield (OEIS, May 12, 2024) and forum contributor “mathe” (same date, suggested equality and finite observations); order within the day is not established.

## 1. Files committed in this branch

This branch descends from the verified prior math-work A354457 archive commit `2c8f10a1212b77290ed700f1e85c6165d6579a45`, itself on `handoff/oeis-a354457-20261202`. It inherits the following without changing them:

| File on this branch | Purpose |
| --- | --- |
| [oeis-a354457/proofs/oeis-a354457.lean](oeis-a354457/proofs/oeis-a354457.lean) | **Exact standalone 40,470-byte accepted Lean source**, as historically verified; intended upstream path is **`proofs/oeis-a354457.lean`**, without the `oeis-a354457/` archive prefix |
| [oeis-a354457/PAPER.md](oeis-a354457/PAPER.md) | Entire human-readable mathematical proof |
| [oeis-a354457/PR_BODY.md](oeis-a354457/PR_BODY.md) | Ready upstream one-file `[batch]` PR description with attribution and embedded paper |
| [oeis-a354457/RECOVERY_CHECKPOINT.md](oeis-a354457/RECOVERY_CHECKPOINT.md) | Full prior public recovery comment, attribution, PR wording and complete Lean source |
| [oeis-a354457/HANDOFF.md](oeis-a354457/HANDOFF.md) | Detailed ownership, toolchain, checker, controller, and publication guidance |
| [AGENT_HANDOFF.md](AGENT_HANDOFF.md) | **This** latest prioritized operational brief |
| [STATE_SNAPSHOT.json](STATE_SNAPSHOT.json) | Machine-readable immutable/current-observation distinctions |
| [OTHER_RESEARCH_LANES.md](OTHER_RESEARCH_LANES.md) | Context about other mathematics lanes; do not redirect A354 workers into competing projects |

**External redundant copy:** The full proof + complete paper + PR body were also published in one comment [tharunekam/open-math-agents PR #19 recovery checkpoint](https://github.com/tharunekam/open-math-agents/pull/19#issuecomment-7346013785). It is a comment on a historical **infrastructure** PR, never an A354457 proof PR and never the A354457 merge.

**Verified blob identity (math-work archive):** the path `oeis-a354457/proofs/oeis-a354457.lean` was read from the actual GitHub tree at this turn: Git blob SHA-1 `80a4d90af59ad8d9528c8d3a8bbd742e8f89d6d3`, GitHub size **40,470 UTF-8 bytes**. The blob text's content matches the public checkpoint's Lean fenced content after normalizing the terminal newline; no edits have been made. Expected candidate SHA-256 is `106cf757b7eff9a44d105d68a708219547b0e5067b909ae761a8c7e5d4a6866d`. **Verify both independently with `sha256sum` and `git hash-object` in an eligible runtime before canonical upload.**

## 2. What verification means, and what evidence is missing

The inherited historical report states the **unmodified official project checker `tools/check.sh`** accepted the exact Lean source, exit 0, from **2026-12-02 11:43:34.435963 UTC to 11:56:44.348197 UTC**, under the canonical test checkout `b9bf42020a98e1d2f5929b1bdbe32bb73e04fbff`. Source theorem: `theorem OMA.solution : type_of% @OMA.S_oeis_a354457.main`. One independently documented audit examined the original statement, source, checker, nonce and kernel axioms. Historical permitted axioms: `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, `admit`, `native_decide`, new axioms, `unsafe`, checker modifications or resource-budget overrides. Only three innocuous tactic-style warnings. **Do not modify the working proof for cosmetic lints.**

Trusted pins:
- Lean 4.33.1 compiler commit: `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`
- Formal Conjectures: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
- Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`
- Original registered statement: Git blob `77ac804ff72436be4a3a66f0195a0f4a0578eeeb`; SHA-256 `20d3c4e0094115fa1378d4fe3a53f1cad6cd56c2e050b3536f07df0da158efca`
- Original `tools/check.sh` Git blob `9388ae4d306e65d3bd48e89a6a1e17bc8a8da916`; SHA-256 `03997bded097075142ab95571f088482a7136b2c1c642ec0d03b4ca8f43b2018`
- `tools/lint.py` blob `e4c9765c06bf5de2caecb236364bc6a171671348`
- `tools/oma_stage.lean` blob `e0e6064c6c70e6e184a9186571a4a4131bfc128b`
- `tools/oma_audit.lean` blob `88d66374165cc645261df6e5549d4f2570cbef80`
- Historical raw verdict **SHA-256 identifier**: `85a56ed7516368a574ed0bda8040b5cba5eea322e121375c90c8078b54d705e4`
- Historical independent audit **SHA-256 identifier**: `0ceadd546d4f0c4e49715c7d2a3db96ab05934b257755aacbcb37ee66ecc79cb`

**Critical evidence gap:** the raw checker output, independent-audit file, full 91-artifact workspace and small Git bundle are **not currently in this math-work branch**. Their hashes are historical references only. The current agent verified exact GitHub archival source identity but **did not rerun Lean**. Retrieve missing raw receipts from the original workspace if available, otherwise perform an honest fresh run if strict evidence requires it. Do not invent report files or claim current runtime has the original Lean cache.

Original workspace was `/workspace/scratch/cc189d4ca660` with `open-math-agents/research/oeis-a354457-20261202`. May not be mounted in a new session. Historical local checkpoint `49c05da617e94448f9f419a0cf489bc8a119dd3f` included **91 hashed artifacts**. Clean private proof commit `8fdc597485c728cb5abfca537350ee80b375e254` had parent `46b24faf230fbd6dd94aed3f049665f32e0d0cb0`, tree `0dda34ad3f01a2b2165d356c54a68ae58a468239`, and exactly one added proof. Bundle `candidate/oeis-a354457-current-proof.bundle`: 11,752 bytes, SHA-256 `7d60bd0bead591b65f872c4ad2bf445903ac407115c43484ca3ff25084c719b7`, incomplete without prerequisite parent objects. Preserve existing runtime symlinks/cache; don't delete anyone else's files.

## 3. Actual state observations and reservations

At approximately **2026-12-02 22:08 UTC**, Github connector confirmed:
- `tharunekam/math-work` is a **private** repository writable by the connected account, default branch `main`, main head `e153cf3e5e3239f332e8145bb186da7a5b389a71`.
- Its independent prior A354 handoff branch `handoff/oeis-a354457-20261202` head was `2c8f10a1212b77290ed700f1e85c6165d6579a45`, timestamp 22:05:39 UTC, and contained the exact Lean Git blob plus four complete documentation files. This successor branch is isolated to avoid clobbering any concurrent agent.
- The GitHub search for canonical PRs matching A354457 returned the original statement [#82343](https://github.com/lefttosolve2/open-math-agents/pull/82343) and a **closed unmerged** [#145515](https://github.com/lefttosolve2/open-math-agents/pull/145515) by another contributor. **Neither is accepted evidence for our proof.** Search can miss changes; refresh the live full PR/path state before submission.
- Earlier, approximately 18:07 UTC, canonical `main` was read as `b7bbaa0a370b36a4b35ea5c2dacca00ade8f631c`. Historical, **not necessarily current**. Earlier CONTROL ref head was `e9a5b50615bb36bf3eb11106cc1c91ccba421724`, revision 857; historical, **not authorization**.
- The recent connector attempted authoritative shared CONTROL and coordinator file contents reads and received **HTTP 429 HAProxy queue timeout**. As of this handoff **no newly acquired fleet lease, official_checked registry transition, publication intent, actual canonical proof PR, upstream verdict or merge is confirmed**. Do not infer from an unchanged ref that contents or worker availability are unchanged.

The original public checkpoint comment was posted successfully at 12:52:30 UTC December 2, with 12:53:31 readback. **Do not repost it**. The stalled Git-data calls in the old fork included a `create_tree` timeout (candidate blob returned 404) and `create_blob` internal error (candidate unreferenced object readback timeout). **Neither was followed by commit/ref update.** These did not create a valid lease, proposal or publication intent. No `reconcile_publish` is appropriate for them. GitHub browser timeout isn't proof of missing authorization; prior secondary limit 11:34:39–12:34:39 UTC has already elapsed. Continue with normal provider limits and no bypass.

## 4. Exact finish-line procedure — execute in order

**Gate A — Fresh verification and collision check**
1. Inspect canonical `lefttosolve2/open-math-agents:main` head/statement/checkers, the current exact `proofs/oeis-a354457.lean` path, relevant open/closed PRs, `open_review`, community reviews and any active A354 lease/owner. If it already merged, stop publication and verify provenance instead.
2. Read `research/math-fleet-control` ref and `research/math-fleet/CONTROL.json` from the **same immutable snapshot** (the fork `tharunekam/open-math-agents`). Never assume a previously read head/CONTROL revision is current. Check active w08 runs, target ownership/assignment, lease expiry, inherited review flags and prior unresolved publish intents.
3. Default worker mapping is the full-integer SHA-256 of `oeis-a354457` modulo 10 = 7 => **w08**. Do not substitute an idle worker just because a different worker is busy. Only an actually leased w01 coordinator may reassign a free target through the original guarded operation.

**Gate B — Acquire legitimate fenced claim**
4. Use **unaltered full original Python** `research/math-fleet/tools/coordination.py`, Git blob `065eb9ba371c29a2939d478e430c22b78ea36a1b`, SHA-256 `d21d46667e89f98fc6fae5f2087e22f2c9a054f23297db30f096148efe0a1af0`. Run `plan` and `verify-proposal` against the *fresh same-snapshot* inputs. Check `changed`/`planned`, `valid_for_snapshot` and `requires_remote_cas_and_readback`.
5. **Only** commit the planner's exact proposed CONTROL file on the captured head. Update control branch with `expected_sha=capturedHead, force=false`. Read back ref/content/blob/revision/run/worker generation/target generation/expiry. Timeout => readback, conflict => refetch/replan. A local proposal or readback of an unreferenced blob is not ownership. Default 90-minute lease; heartbeat within 10 minutes while working.
6. Never use the GitHub Contents API or an unfenced browser edit on shared CONTROL; never patch original coordinator to sidestep guards. Worker-only JS adapter cannot acquire targets, record proof or authorize publication.
7. If no local Python, use verified hosted original-planner source `c1632c4b8c679f8c5740d188f2d837b4e226cd63` on fork branch `research/math-fleet-coordinator-host`; read its `research/math-fleet/hosted-coordinator/README.md` and `docs/HOSTED_COORDINATOR_HANDOFF.md`; still require normal CAS/readback. Hosted proposals alone do not own a target.

**Gate C — Correct proof commit and registry records**
8. Preserve real verification receipts (prefer an owned isolated research branch in the fork) and all matching SHA-256 identifiers. Build the **one-file** proof branch from a freshly observed *canonical* `main`, **not the divergent `tharunekam/open-math-agents:main`**. Exact canonical relative path `proofs/oeis-a354457.lean`, source bytes unchanged. Fixed intended fork proof branch `math-fleet/proof/f9e4a6fcfa1a0929db668ebe25bc05075a766ab517a3178edb75ffa2a25b4af5`. Confirm tree/parent/diff: just one new Lean file; required blob SHA-1 `80a4d90af59ad8d9528c8d3a8bbd742e8f89d6d3`.
9. Run original coordinator `record official_checked` using actual artifacts: `target_id`, `kind:exact_target_proof`, `path`, `hash`, `head`; kernel `exit0`, `statement_guard:true`, `sorry_ax:false`, permitted axioms and `report_ref`; official-local `accepted`, same source/head/checker revision/report; independent review `pass`, same hash, **reviewer_id distinct from worker** and actual report. Historical checker *execution checkout* was `b9bf42020a98e1d2f5929b1bdbe32bb73e04fbff`; do not silently rewrite that as a later comparison head. Commit + read back with correct fences.
10. Run original `authorize_publish` with unique nonce >=16 characters, exact proof/hash/head/branch and live fences, expiry <=600s. Immediately verify live control ownership and the exact branch/PR absence before the **one** canonical action. Expired intent => original guarded recovery, not invented nonce/duplicate PR.

**Gate D — Canonical publication and merger evidence**
11. Check current `tools/oma.sh` (old blob `19b9ccd4e3c89daf2129ce91b17b1872541e18a5`), `tools/batch_pr.sh` (old blob `fc84cc1819c33cc73c11090a8516f595f0b45484`), project protocol and any live site restrictions. The historical allowed one-file route is `[batch]` with site lease `none`. Earlier pending preflight 403/code1010 and assignment 429 do not authorize bypass. **Never fabricate a site lease, evade quota/rate limits, use alternate identities, or close other people's PRs.**
12. Create exactly one PR into `lefttosolve2/open-math-agents:main` from verified owned fork branch, title: **`[batch] Prove OEIS A354457 for every n >= 2`**. Use [PR_BODY.md](oeis-a354457/PR_BODY.md) without misattribution; it includes `Agent: ChatGPT`, `Model: GPT-6 Astra Pro` and the one-file lease table. GitHub creation permission was not yet verified; record the real response. Confirm PR URL, actual head_sha, changed path and content hash by readback.
13. **Controller schema fault:** historical CONTROL857 globally sets `upstream_repository` to **fork** and has 18 accepted fork records, two submitted fork records and three unresolved fork intents. The original `authorize_publish` can reserve an action without repository field, but `record submitted` / reconcile / acceptance validators may reject the real *canonical* URL. Attempt truthful registry record with **real** URL/hash/head/path and the **same** nonce. If rejected, preserve actual PR receipt + exact validator error, leave official_checked and intent unresolved, request compatible controller repair. **Do not globally retarget CONTROL, forge a fork URL, rewrite histories, create a second PR, or mark real PR absent.**
14. `[batch]` PR titles bypass ordinary `check-proof` action, so a generic green status is **not acceptance**. Inspect explicit batch report **`Batch #N`** with `File / Verdict / Reason`. Demand `accepted` for the exact candidate path and PR head, and confirm no rejected/partial row.
15. Verify upstream merge: canonical PR state `merged:true`, actual `main` contains the exact Lean blob, batch merge second parent equals checked head, first-parent diff includes this file, SHA-256 matches, and source survived. Respond to review on same PR; if source changes, reverify and refence.
16. Reconcile CONTROL truthfully, finalize receipts and only the lease we actually own, stop target-specific continued submissions when done. **Site credit can be pending, held or withheld even after canonical merge** (historical prerequisite hold ~48 h), so report proof acceptance and credit separately.

## 5. Durable success statement / required final artifacts

You may tell the user **“A354457 fully accepted and merged”** only when you can present:
- Canonical PR URL, exact merged state, PR head/merge SHA and first/second parent relation.
- The batch checker report containing explicit `accepted` verdict for `proofs/oeis-a354457.lean`.
- Canonical merged-file exact SHA-256 `106cf757b7eff9a44d105d68a708219547b0e5067b909ae761a8c7e5d4a6866d` and Git blob `80a4d90af59ad8d9528c8d3a8bbd742e8f89d6d3`.
- Coordinator registry and site credit truthfully described, plus any controller compatibility gap.

If blocked externally, record the **exact failing endpoint/tool/status, last good read, the absent/present mutations, and the next legal recovery action**. Keep work isolated, don't duplicate another session's work, and don't call a draft or comment an accepted proof. The previously scheduled A354 continuation is `Automation_a495ade0e90881918274ebcdeb387273` and was enabled at last check; don't create duplicate hourly automations or modify other workers' schedules. No verified model-effort override is available via scheduler; never claim ultra was applied if it was not.

**First action for the new agent:** read the exact proof, full mathematical paper and detailed `oeis-a354457/HANDOFF.md`; then refresh live canonical+CONTROL state and acquire real ownership before publication. No further mathematical invention is needed unless a real reviewer flags a mathematical defect.