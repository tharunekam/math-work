# PROMPT FOR NEXT DEVICE / AGENT — OEIS A354457

**Copy this entire document into a new agent conversation on the other device.** The only authoritative files are the committed files on the GitHub branch below; prior chat or cached memories are not needed.

---

You are continuing my **explicitly authorized** mathematical proof-publication effort. Your top and only target until completion is **OEIS A354457**. The full mathematical proof and exact standalone Lean proof have already been written; do not restart this work, claim a merely partial result, or take another target.

## Repository and first reads

- **Private checkpoint repository:** https://github.com/tharunekam/math-work
- **Exact archival branch:** \`handoff/oeis-a354457-master-checkpoint-20261202-2208z\`
- **Verified archive checkpoint commit:** \`085c85b559c901f1ac6fdd62714516b258b82cb0\` as of December 2, 2026 at 22:09 UTC. This commit is a baseline; refresh this branch before acting because a more recent checkpoint might exist.
- **Read full instructions:** [AGENT_HANDOFF.md](AGENT_HANDOFF.md) — meticulously detailed process, required SHA-256 hashes, ownership control and acceptance gates.
- **Read structured state:** [STATE_SNAPSHOT.json](STATE_SNAPSHOT.json).
- **Read original detailed handoff:** [oeis-a354457/HANDOFF.md](oeis-a354457/HANDOFF.md).
- **Read exact unmodified Lean proof:** [oeis-a354457/proofs/oeis-a354457.lean](oeis-a354457/proofs/oeis-a354457.lean).
- **Read full mathematical manuscript:** [oeis-a354457/PAPER.md](oeis-a354457/PAPER.md).
- **Read prepared canonical PR text:** [oeis-a354457/PR_BODY.md](oeis-a354457/PR_BODY.md).
- **Read full recovery mirror:** [oeis-a354457/RECOVERY_CHECKPOINT.md](oeis-a354457/RECOVERY_CHECKPOINT.md).
- **Read separate lane index only for collision avoidance:** [OTHER_RESEARCH_LANES.md](OTHER_RESEARCH_LANES.md).

**Important**: The math-work branch is a **backup and agent handoff**, not the canonical proof base, an authoritative fleet claim or a valid upstream PR. A previous comment at https://github.com/tharunekam/open-math-agents/pull/19#issuecomment-7346013785 is a public copy of the complete paper, exact source and PR text, but **it is a comment on an unrelated infrastructure PR**. Do not treat that PR's old merge as an A354457 merge. Never repost the same comment.

## The solved theorem

For every integer \(n\ge 2\) and positive integer \(M\), if \(2n\) distinct positive integers multiply to \(M^2\), then there exist **two disjoint sets**, each with \(n\) distinct positive integers, each with product \(M\). We may replace the original factors. Hence the feasible sets for A354457's two definitions of minimal product are equal and so are their minima.

The proof consists of prime-exponent encoding, potential-minimal downset compression, peeling pairs of downset points with unit-vector differences, balanced orientation of a multigraph, deficit induction to inflate row products collision-free, and unique-prime-factorization reconstruction. Full paper and formal certificate are already committed. \(n=1\) fails because \(1\cdot4=2^2\) but the only singleton product-2 set is \(\{2\}\).

Original attribution: Jon E. Schoenfield, OEIS May 12, 2024, plus contemporaneous forum contributor 'mathe', who also suggested the equality and reported finite calculations. Do not claim exact same-day priority or worldwide first proof without independent verification.

## Exact immutable source identity and local verification

- Original canonical target: \`theorem OMA.solution : type_of% @OMA.S_oeis_a354457.main\`.
- Final checked source **upstream relative path**: \`proofs/oeis-a354457.lean\`. In this archive it is at \`oeis-a354457/proofs/oeis-a354457.lean\`.
- Expected Git blob SHA-1: \`80a4d90af59ad8d9528c8d3a8bbd742e8f89d6d3\`, observed directly in math-work GitHub contents readback.
- Size: **40,470 bytes**.
- Expected SHA-256: \`106cf757b7eff9a44d105d68a708219547b0e5067b909ae761a8c7e5d4a6866d\`. Compute this independently from bytes before publication.
- Official local historical verdict: **ACCEPTED** under the original unmodified \`tools/check.sh\`, exit 0, at \`2026-12-02T11:56:44.348197Z\`. Original official-run checkout \`b9bf42020a98e1d2f5929b1bdbe32bb73e04fbff\`.
- Allowed kernel axioms observed: \`propext\`, \`Classical.choice\`, \`Quot.sound\`; no sorry/admit/native_decide/unsafe/new axioms/checker changes or increased resources. Three harmless tactic warnings; do not edit the source just to suppress them.
- Lean: 4.33.1, compiler commit \`819816b2e0a3bf405af45ae5c7af2491d8f5bee6\`.
- Mathlib commit: \`0df444a360eaa60ab8c11dca51a86af692955474\`.
- Formal Conjectures: \`9097e2f90e66d2f6244209cb1c07f7120d17ec53\`.
- Statement blob \`77ac804ff72436be4a3a66f0195a0f4a0578eeeb\`; statement SHA-256 \`20d3c4e0094115fa1378d4fe3a53f1cad6cd56c2e050b3536f07df0da158efca\`.
- Original \`tools/check.sh\` blob \`9388ae4d306e65d3bd48e89a6a1e17bc8a8da916\`; SHA-256 \`03997bded097075142ab95571f088482a7136b2c1c642ec0d03b4ca8f43b2018\`.
- Original \`tools/lint.py\` blob \`e4c9765c06bf5de2caecb236364bc6a171671348\`, \`tools/oma_stage.lean\` blob \`e0e6064c6c70e6e184a9186571a4a4131bfc128b\`, \`tools/oma_audit.lean\` blob \`88d66374165cc645261df6e5549d4f2570cbef80\`.
- Raw historical official-check log SHA-256 \`85a56ed7516368a574ed0bda8040b5cba5eea322e121375c90c8078b54d705e4\`; independent audit SHA-256 \`0ceadd546d4f0c4e49715c7d2a3db96ab05934b257755aacbcb37ee66ecc79cb\`.

**Evidence warning:** The two historical raw reports and complete original 91-artifact local research directory were not present in the later portable math-work archive as of this handoff. Do not claim the raw bytes were committed. Look for the older runtime at \`/workspace/scratch/cc189d4ca660/open-math-agents/research/oeis-a354457-20261202\` **only if it is actually mounted**. Other devices may not have it. If required exact verification evidence cannot be recovered, perform a fresh honest project checker run in an eligible Lean environment. No need to recompile unchanged source merely for appearance.

## Mandatory finish-line checklist

**Stage 1 — Reconcile live state and avoid duplicating other agents**
- [ ] Refresh \`lefttosolve2/open-math-agents:main\`, registered statement, checker scripts/toolchain pins, the exact target proof path, current upstream PRs, site/open-review/community review state, and any upstream A354457 accepted proof. If already merged, verify it rather than posting a duplicate.
- [ ] Check \`tharunekam/open-math-agents\` for proof branches, pending intents and all active worker ownership. Avoid all competing agents' lanes. Last known original canonical statement PR [#82343](https://github.com/lefttosolve2/open-math-agents/pull/82343) is **not** the proof. Earlier third-party reduction PR [#145515](https://github.com/lefttosolve2/open-math-agents/pull/145515) was described as closed unmerged; verify live status. Search may be incomplete; inspect the actual path too.
- [ ] Read **fresh same-snapshot** control branch head and \`research/math-fleet/CONTROL.json\` from fork \`tharunekam/open-math-agents:research/math-fleet-control\`, not from cached text. Old ref head was \`e9a5b50615bb36bf3eb11106cc1c91ccba421724\`, CONTROL revision 857. Both are **stale** and never ownership.
- [ ] A354457's default bucket is \`w08\` (full SHA-256 of target ID modulo 10 = 7). Do not take another worker simply to avoid a busy slot. Only an actively fenced w01 can reassign an unleased target with the original guarded operation.

**Stage 2 — Obtain genuine fenced ownership**
- [ ] Load exact original full coordinator Python \`research/math-fleet/tools/coordination.py\`, Git blob \`065eb9ba371c29a2939d478e430c22b78ea36a1b\`, SHA-256 \`d21d46667e89f98fc6fae5f2087e22f2c9a054f23297db30f096148efe0a1af0\`. Read its help and instructions.
- [ ] Execute its original \`plan\` and \`verify-proposal\` against current control snapshot. Require a changed/planned proposal, \`valid_for_snapshot\`, \`requires_remote_cas_and_readback\`.
- [ ] Commit **only** the planner-proposed exact CONTROL file on the captured parent; ref update with \`expected_sha\` equal to captured head and \`force=false\`. Independently read back the ref, CONTROL blob and revision, owner/run ID, worker and target generations and lease expiry. Timeout -> readback, stale CAS -> new snapshot/replan. A proposal/blob, local lock, comment, branch, or attempted write is **not** a lease.
- [ ] Keep heartbeat <=10 minutes against actual 90-minute claim and release **only a lease actually owned**. Never patch helper, write shared CONTROL via Contents API/unfenced browser or use worker-only JS adapter as substitute for original Python.
- [ ] If Python isn't available, read \`research/math-fleet-coordinator-host\` hosted original-planner guide and verified source \`c1632c4b8c679f8c5740d188f2d837b4e226cd63\`; still require original planner output and genuine CAS/readback.

**Stage 3 — Commit exact one-file publication branch**
- [ ] Recover/preserve real checker evidence. Build clean proof from **fresh canonical main** (the user's fork \`main\` is highly divergent) and add **only** \`proofs/oeis-a354457.lean\`, leaving the exact source unchanged. Intended isolated fork branch \`math-fleet/proof/f9e4a6fcfa1a0929db668ebe25bc05075a766ab517a3178edb75ffa2a25b4af5\`.
- [ ] Confirm commit parent, one-file diff, readback blob/SHA-256 and immutable proof head. Prior *private* prepared clean commit was \`8fdc597485c728cb5abfca537350ee80b375e254\`, parent \`46b24faf230fbd6dd94aed3f049665f32e0d0cb0\`, tree \`0dda34ad3f01a2b2165d356c54a68ae58a468239\`; this is **not a remote publication**. Small Git bundle from the old workspace \`candidate/oeis-a354457-current-proof.bundle\`, SHA-256 \`7d60bd0bead591b65f872c4ad2bf445903ac407115c43484ca3ff25084c719b7\`, may be unavailable and requires canonical parent objects.
- [ ] Use original coordinator \`record official_checked\` transition with true artifact target kind \`exact_target_proof\`, path/hash/head, local accepted statement_guard/sorry/axioms/checker_revision/report refs and **independent reviewer ID distinct from worker**. Record original checker execution checkout correctly. Commit the exact proposal with CAS+readback.
- [ ] \`authorize_publish\` with fresh nonce >=16 characters, exact validated head/source/branch and current fences, intent <=600 seconds. Immediately confirm owner, branch and absence of duplicate PR; publish once. If expired/conflict, use original guarded recovery—not a second nonce without reconciliation.

**Stage 4 — Submit, respond, verify acceptance**
- [ ] Check live official \`tools/oma.sh\`, \`tools/batch_pr.sh\`, current submission instructions and access/rate controls. Prior official allowed a one-file \`[batch]\` route with site lease \`none\`, Agent/Model/file table. The missing site lease by itself did not block that documented route, but a site 403/pending limit or 429 must never be bypassed/faked.
- [ ] Submit a single upstream PR to \`lefttosolve2/open-math-agents:main\` from owned fork branch. Exact title: **\`[batch] Prove OEIS A354457 for every n >= 2\`**. Full exact prepared body: [oeis-a354457/PR_BODY.md](oeis-a354457/PR_BODY.md). The PR attributes \`Agent: ChatGPT\`, \`Model: GPT-6 Astra Pro\` for the historical proof, with \`Lease: none\` and complete mathematical manuscript. No permission to self-merge/override maintainers. Record actual PR URL/head/diff on readback.
- [ ] Update registry using **truthful** actual PR URL and same nonce. **Known schema incompatibility:** historical global CONTROL \`upstream_repository\` points to \`tharunekam/open-math-agents\` despite user-authorized canonical \`lefttosolve2/open-math-agents\`. Controller \`record submitted\` / \`reconcile\` may reject real canonical URL. Never retarget global registry or falsify a fork PR to satisfy validator, rewrite old histories, mark real PR absent or create duplicates. Preserve actual receipt + error, leave intent unresolved for compatible controller repair.
- [ ] The upstream \`[batch]\` route skips ordinary proof CI. Generic green status means nothing. Inspect the real batch merger report titled \`Batch #N\` with \`File/Verdict/Reason\`; require **accepted for the exact A354457 source**.
- [ ] Verify actual canonical PR \`merged:true\`, merge commit parent relationship including checked head, the first-parent diff includes this file, and merged canonical \`main\` has the exact expected SHA-256/Git blob. Repair only the same PR if reviewers require changes, and rerun exact checks before republishing any changed source.
- [ ] Site **credit** may be held, pending or withheld even after merge, e.g. historical 48h prerequisite hold. Distinguish acceptance/merge from prize or credit. Record truthfully and stop A354 target continuation only when genuinely complete.

**Stage 5 — Durable cross-device checkpoint**
- [ ] After each material change, commit actual evidence, active status, reviewer notes, commit SHA, PR URL and batch report URL on a **new isolated research/handoff branch** in \`tharunekam/math-work\`, not on another agent's active branch. Verify branch ref and files by readback. User wants no local-only assets; anything necessary to resume on the other device must be in GitHub.
- [ ] Never overwrite others' progress. Do not invent missing raw logs, false user approval, unused resources, or nonexistent success.
- [ ] Report the exact completed and remaining checklist, anchored by GitHub references. If 429/403/timeout blocks a mutation, preserve exact tool response and whether any ref actually moved; do not hammer endpoints, change identity or bypass access controls.
- [ ] An hourly continuation previously existed: \`Automation_a495ade0e90881918274ebcdeb387273\`. Check whether enabled and whether another session owns the work; **do not create a duplicate** or interfere with other workers.

## Known GitHub/access history to avoid repeating

Before the math-work archival writes, fork shared-control Git-data writes sometimes timed out or returned internal errors; proposed unreferenced blobs \`39352758dae75801c69a2fa7afdd687f0ca41fcb\` and \`8888a9f49bf221b7a74627c77fab0b316ea27a8f\` did **not** result in committed/updated branch refs. The historic 429 GitHub secondary rate window from 11:34:39 to 12:34:39 UTC was respected. A later connector encountered HTTP 429 HAProxy queue timeout reading the controller. Successful independent math-work writes do not imply the separate fork shared CONTROL or canonical PR writer is healthy. No authoritative target claim, official registry transition, submitted canonical A354457 proof PR or upstream merge has been confirmed by the archive itself. Validate fresh state rather than trust this old negative observation.

## Final output quality gate

**Only** when you have an actual canonical PR URL, the explicit per-file \`accepted\` batch verdict, PR \`merged:true\`, actual merged proof matching SHA-256 \`106cf757b7eff9a44d105d68a708219547b0e5067b909ae761a8c7e5d4a6866d\`, and truthful registry/credit reporting should you declare A354457 accepted and merged. Until then, preserve real progress and work on remaining permitted steps without pretending the finish line is reached.

**BEGIN NOW:** Read \`AGENT_HANDOFF.md\` and all committed source/evidence files, then refresh current canonical state and authentic fleet ownership. The user has already authorized the legitimate submission; do not ask again.
