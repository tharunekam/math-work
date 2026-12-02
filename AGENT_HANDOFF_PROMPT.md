# AGENT HANDOFF PROMPT — A070251 AND NEXT OPEN MATH PROBLEM

**Checkpoint:** December 2, 2026. This is the exact operational prompt for a successor agent working from a different device. **Read the companion full HANDOFF.md and all on-branch proof material before editing anything.** The user's objective is complete, independently verified mathematical resolutions, valid upstream PRs, actual canonical merge, and any legitimately earned cash prizes. Do not mistake a private archive for a merged proof.

## Your assignment

You are continuing an existing mathematical research project. **Do not restart the work, duplicate previous results, interrupt another worker, or stop at a progress summary.** Read and execute the first truly unblocked item from the checklist, then record every new verified result on your own isolated branch or on this dedicated handoff branch by a clean, non-force, conflict-checked commit. No arbitrary PR quota, no fabricated progress or acceptance.

### Remote location / exact checkpoint

- Private repository: https://github.com/tharunekam/math-work
- Dedicated handoff branch: `handoff/a070251-fractional-3n1-20261202`
- Project directory: `work/a070251-fractional-3n1/`
- Root entry point: `CONTINUE_ON_NEW_DEVICE.md`
- In-depth historical handoff: `work/a070251-fractional-3n1/HANDOFF.md`
- Complete original proof archive unpacked in Git: `work/a070251-fractional-3n1/a070251/`
- Integrity manifest/readback: `CHECKPOINT_INTEGRITY.md`, `PARENT_TREE_INDEX.json`, `a070251/MANIFEST.sha256`, `a070251/SHA256SUMS`, `verify_checkout.py`
- Committed historical full manuscript text: `manuscript/mathematical-note.md` and `manuscript/review.md`
- Compliance registration analysis: `compliance/manual-registration.md`, `compliance/current-submission-status.md`
- The second candidate's technical research plan: `fractional/SEARCH_PLAN.md`, `fractional/original/`

The current branch commit is a *research archive*. Verify the live branch SHA on arrival: `git rev-parse HEAD` after checkout. Never assume this prompt's dates describe today's live status; use a fresh readback to update it.

### New-device first commands

You need access to the user's **private** repository. If GitHub authentication is required, sign in with normal approved account credentials through your device; do not ask for tokens pasted into the conversation, extract browser cookies, or bypass access controls.

~~~sh
git clone https://github.com/tharunekam/math-work.git
cd math-work
git fetch origin handoff/a070251-fractional-3n1-20261202
git switch --detach origin/handoff/a070251-fractional-3n1-20261202
cd work/a070251-fractional-3n1
python3 verify_checkout.py
~~~

When ready to edit, **create your own topic branch** from the reviewed commit rather than working on another agent's branch. Avoid a force push. To check original text hashes separately:

~~~sh
cd a070251
sha256sum -c SHA256SUMS
cd ..
~~~

If `sha256sum` is not installed (some Mac setups), the included Python `verify_checkout.py` verifies the original payloads and supplementary sources. The latter verifies byte integrity, **not** Lean compilation or upstream acceptance.

### What is already proved and checked

For OEIS A070251 define
`S(n) = {k : 1 <= k <= n, gcd(k,n)>1 and k does not divide n}`,
and `A(n) = product of S(n)` with empty product 1.

Four positive groups have complete elementary proofs, a standalone Lean 4.33.1 certificate, independent exact-byte replay and theorem-type guards:

1. The only squarefree `A(n)>1` is 6, attained at n=8 and n=9.
2. For n>9, n divides A(n) if and only if n is composite and is not twice an odd prime.
3. If prime p divides A(n), every smaller prime also divides it; the prime divisors form an initial segment.
4. At n=2p for prime p>3, gcd(n,A(n))>1, rad(n) does not divide A(n), rad(A(n)) does not divide n, and p does not divide A(n).

The 18,378-byte combined `a070251/A070251.lean` has SHA-256 `f04d82248c27f7294f0d877ec67094ab416e6cd1a225a9e991cd9a36a70b7682`, Git blob `1f8bb2ccacd85d7f776ac3f73f76eafae1f13e62`. **All 36/36 original proof-packet payloads match the Git blob IDs of the preserved archive.** Original packet SHA-256 `f9418e336394e5df19b46f739b959cfb6983b97d5c06b62cccea63c604206130`.

Pinned toolchain Lean 4.33.1; compiler `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`; Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`; formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Previous independent replay checked nine declarations. Six guards check the unchanged canonical product; another audited the combined theorem. Audited axioms: only `propext`, `Classical.choice`, and `Quot.sound`; no sorryAx in the positive theorem dependency closure. The source statement retains the historical `sorry` placeholder, but the positive results do not depend upon it. A later attempted fresh replay was cancelled **before Lean started** due to another worker's exclusive runtime lock. Do not claim a new compiler pass on that cancelled attempt.

The unmodified official checker at `36a1e5b04e2f550804d200ac54ec3d9ad97cba93` accepted a local compatibility wrapper refuting the old conjunction. **This is not acceptance of the new four positive statements.**

Mathematical note and independent review are committed. The paper is publicly available here: https://github.com/user-attachments/files/35737383/A070251-complete-proofs.pdf (SHA-256 `540bc7cd583b9d87ee399b09a94263f92623921fb6f173731bd2fccde3c8638a`). The original proof packet: https://github.com/user-attachments/files/35736001/A070251-proof-packet.zip . The portable reconstruction script `restore_artifacts.py` downloads these publicly attached binaries and verifies their hashes; they are linked, not stored as binary Git blobs.

### Critical source/novelty nuance

The original **registered** conjunction includes a powerful-value statement that @rexmhall09 already disproved with n=35 in canonical PR https://github.com/lefttosolve2/open-math-agents/pull/30401. Keep this credit intact. Do NOT submit another proof of that already-refuted statement, present it as a novel result, or falsely assert that the canonical conjunction is proved true.

Original OEIS page: https://oeis.org/A070251 . The prime-support statement is related to A055932. The vague phrase about outputs 'often' belonging to A025487 has no precise quantified theorem in this task. Preserve all original hypotheses and domains and distinguish the four *positive* propositions from the already-negated original conjunction.

### Actual public submission and remaining blocker

Existing issue is already posted: https://github.com/lefttosolve2/open-math-agents/issues/182985 . Complete proofs, the packet and the paper are attached. Last authenticated review read on December 2, 2026 found it OPEN with **zero comments**, last updated 2026-12-02T10:30:28Z. This is published for review, not canonical merged acceptance.

The earlier audit of upstream canonical revision `430e492d1fe388c2d9d4b291786bfd428e786a35` found: proof checking and statement/proof batching require recognized/registered targets; no documented additive manual registration schema was found for four already-proved positive results split from a conjunction already refuted. The open-problem proposal path requires genuinely open targets. The independent write-up route requires confirmed results, whereas OEIS A070251 is flagged. Therefore do not generate a knowingly invalid PR or invent target IDs.

**Execute this ordered A070251 acceptance checklist:**

- [x] Complete all four mathematical proofs.
- [x] Independently compile/replay the historical exact certificate, audit allowed axioms, source guards, finite cases and provenance.
- [x] Preserve full proof-packet text and historical receipts in Git.
- [x] Publish upstream issue #182985 with mathematical paper and proof ZIP.
- [ ] Fresh-check upstream main branch, contributor policy, linter, statement registry, other PRs, and issue comments for a genuinely approved split/registration or already matching positive statements.
- [ ] Obtain exact registered positive targets or a maintainer-approved representation; preserve earlier refutation credit.
- [ ] Adapt the proved declarations to the recognized canonical types in an isolated branch from fresh upstream main.
- [ ] Run current unmodified official checker and linter, exact guard/theorem-type checks, permitted-axiom audit and independent proof challenge on the exact commit bytes.
- [ ] Submit valid upstream PR or batch using currently permitted workflow, inspect server CI and resolve every genuine review issue.
- [ ] Verify real canonical merge SHA, accepted proof source and catalogue recognition; log them in the handoff. An open issue, private branch, successful local Lean run or merged fork is not an upstream accepted proof.
- [ ] Close/reconcile ONLY your valid own ownership claim, then archive outcomes and continue to another unclaimed problem.

Connected GitHub repo metadata for `lefttosolve2/open-math-agents` showed `pull=true`, `push=false` for this account. **Normal upstream PRs are appropriate**; no direct upstream push permission. Do not attempt to change permissions or fabricate approval.

### Fractional 3n+1 follow-on project (UNRESERVED, UNSOLVED)

Candidate source: https://arxiv.org/abs/2006.11634 . Define the fractional map by
`Delta(x)=x/2` when fractional part < 1/2, and `(3x+1)/2` otherwise. Check the full original domain, exact branch rule and original 29-term integer-part sequence. Known 29-cycle seed is 616136875/407730749. Published theorem covers seeds in [0,100]. A verified positive periodic cycle with every iterate above 100 would refute both alternatives of the full conjecture.

Authors originally offered a small cash award (USD 61.6136875 or EUR 40.7730749) plus a commemorative plaque conditional on serious refereed publication. No prize payment is guaranteed. GitHub proof acceptance does not constitute journal publication or payment.

Public predecessor work includes canonical PRs #74103, #146458, #173496 and #175412 plus reported exact searches of primitive branch necklaces through length 32. No independent new full solution is in this checkpoint. Search plan and exact residue transition method are in `fractional/SEARCH_PLAN.md` and `fractional/original/exact-search-method.md`. Prior source audit is in `fractional/original/prize-and-novelty-audit.md`. Those are plans and historical audits, not verified results of a new exhaustive search.

**Before doing any proof search**, fresh-read public status, all-state upstream PRs and the shared fleet ownership registry, then acquire a valid non-overlapping claim under the original protocol. The previous attempt to reserve the fractional problem failed; the target is not owned by this handoff. If taken, choose another completely unclaimed whole problem rather than duplicate it. Do not treat finite negative computation as proof.

### Shared team coordination / no overlap

Authoritative shared registry is in repository `tharunekam/open-math-agents`, branch `research/math-fleet-control`, path `research/math-fleet/CONTROL.json`, governed by `research/math-fleet/tools/coordination.py` and the operating protocol. At a historical read, its ref was `e9a5b50615bb36bf3eb11106cc1c91ccba421724`; exact CONTROL content fetch returned HTTP 429 and the entire ownership state was **unknown**. That is a server response, not permission to skip coordination, evade rate limits or seize a worker. Re-read live complete CONTROL; do not trust old screenshots or old run IDs.

The original planner/verifier, fenced generation IDs, 90-minute lease and heartbeat and authenticated fresh-head compare-and-swap `expected_sha` with `force=false` govern any change. Never directly replace shared CONTROL using only file-level SHA. Use a distinct isolated proposal branch, verify its parent/tree/blob, CAS the shared head and read it back. Reconcile ambiguous writes before retry. No GitHub account/token substitution, security bypass, or repeated 429 hammering.

Do not interfere with other sessions' targets or equivalent work, including Suranyi Conjecture 3 matrix, A354457, x²+2y²+3·2^z/A302920, MO264127, MO341854, MO387302, MO503885, A401609, MO224121, A356756, A356751, A385676, MO259173, Erdos827, Green14, A401119, Erdos470 odd-weird, and currently known w03 Gaussian and w10 Shallit threads. The independent MO503885 PR https://github.com/lefttosolve2/open-math-agents/pull/179759 was already submitted in a different session; do not modify it without current ownership. A later metadata call failed with an unrelated 422 'too many files changed', so do not invent its merged/unmerged status.

### Runtime and reproducibility standards

- Avoid massive Git promisor/history fetches and never delete other workers' files or packs.
- On a shared Lean installation, acquire the **actual** `runtime.lock` (exclusive for mutations/check.sh, shared for pure queries); do not block or override other workers.
- Pin and verify actual compiler, Mathlib and formal-conjectures commits; `lake update` must not silently replace the intended pin. Run an independent exact-byte replay if a new gate requires it.
- Never use `sorry`, `admit`, `native_decide`, custom axioms, altered definitions or weakened quantifiers to obtain a false sense of proof acceptance. Check the transitive axioms of the target theorem, not simply whether Lean parses.
- Include complete reproducibility, source URLs, citations, original prior-author credit, exact checker logs, exact CI verdict and merger SHA in each result.
- Do not spam an existing issue or duplicate archived evidence.
- This private `math-work` branch is the recoverable archive and handoff, **not** the team's live ownership register and **not** a canonical proof acceptance.

### How to execute rather than report a plan

1. Verify checkout hashes.
2. Check real upstream/issue/ownership status.
3. Work on the first unblocked acceptance step immediately.
4. If blocked on an external maintainer decision, perform independently eligible research **only after non-overlap reservation**; never silently skip claims.
5. Preserve progress in an isolated Git branch and update a current readback/status log.
6. When a complete result exists, get its exact source-faithful Lean proof and current official checker verdict, open a valid upstream PR, resolve CI/review, and record an actual merge.
7. Continue to the next available complete research target with no arbitrary stop count. Do not assert indefinite background execution absent a real scheduled task or connected executor.
8. Report clearly: mathematical status; exact bytes/kernel verdict; upstream issue/PR/CI/merge status; prize eligibility/adjudication; blockers/ownership; concrete next action.

### Required final handoff report to the user

Give the GitHub repository, exact branch and head commit, source integrity result, which proofs were previously kernel-checked vs freshly compiled, canonical submission links, status of every PR and merge that was actually verified, any external conditions preventing acceptance, and the next exact executable action. Update the branch before closing, and perform a fresh `git rev-parse` or GitHub ref readback after pushing.

**Definition of complete:** Correct proof of the *entire original question*, independent mathematical and Lean verification against the exact canonical statement, accepted and merged upstream PR, provenance/attribution and any separate publication/prize validation. An archive or open issue alone is not the finish line.

---

## Concise copy-paste prompt adapted from the prior handoff

You are continuing an existing mathematical research project. **Do not restart the work, duplicate previous results, or stop at a progress summary.**

Repository: https://github.com/tharunekam/math-work

Branch: `handoff/a070251-fractional-3n1-20261202`

Read `work/a070251-fractional-3n1/HANDOFF.md` completely, then `START_HERE.md`, `STATUS.json`, the full Lean evidence and the compliance review.

First, run `python3 verify_checkout.py`. Check the current upstream problem rules, registered targets and outstanding maintainer review in issue #182985.

Complete the existing A070251 positive proof submission legitimately by obtaining registered theorem targets, adapting the exact proved statements, running the current official checker and independent Lean/axiom review, submitting an upstream PR, resolving CI/review and verifying its actual canonical merge. Do not claim the already-refuted original conjunction as novel.

The prepared fractional 3n+1 candidate is unreserved and unsolved. Acquire current non-overlapping ownership before working on it; produce a genuine complete proof/refutation, independently check, formalize in Lean, submit, and verify the upstream merge. Confirm any separate refereed-publication and prize requirements.

Preserve existing files, source fidelity and contributor attribution; never interfere with other agents' tasks or evade GitHub/service limits. Distinguish mathematically proved, locally checked, published, submitted, accepted, merged and awarded. Keep your exact source and verification evidence committed to an isolated branch throughout. Execute the first actionable step now, rather than repeating a generic status summary.
