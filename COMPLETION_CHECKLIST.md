# Completion checklist — both targets

**Status: NOT COMPLETE.** This is the evidence-based master checklist for the existing Shallit and Suranyi effort. Machine-readable companion: [COMPLETION_LEDGER.json](COMPLETION_LEDGER.json). Verified private checkpoint: `e20bf7762fd43643f833f275c676eaf852af7b2b`. Review the ledger before any next task. Check boxes only after actual evidence is recovered, independently checked and committed. A historical PASS, proposed PR, auxiliary theorem, or private merge is not a completed canonical gate. Do not use a percentage to imply how close an open mathematical problem is to solution.

## Critical path

1. Recover live root/coordinator, frozen Suranyi 19-file packet and latest Shallit 1208-file checkpoint, or obtain exclusive collision-free transfer. Restore a clean pinned execution environment. Private archive access is working; original execution context remains unavailable. Do not bypass the sole shared writer.
2. Suranyi: complete mathematical disproof is already established. Recover the exact verified source/receipts, or reconstruct only if required and freshly verify; resolve permitted canonical curation for an already solved unregistered result. Publish/submit once, verify official CI and canonical merged=true. Document prize disposition (no offer verified).
3. Shallit: after verified handoff, solve the exact all-shifts/all-orders problem, not an auxiliary classifier. Independent review, faithful full Lean theorem, local checker, official CI and canonical merge. In parallel establish valid statement/registration and current prize terms through authorized channels.
4. Assemble complete prize packet, submit only through authorized issuer route when eligible, preserve adjudication and actual payout/disposition. Then conduct final independent audit of both lanes. Continue the single existing hourly task; no duplicate schedules.

## How to use

For each gate record immutable file/commit hashes, exact URLs/receipt identifiers, current owner and reviewer, date, actual outcome and next action. Update both the checklist and machine-readable ledger together in a new private checkpoint. On changed proof/statement/pins/PR head, invalidate dependent stale verification. Do not mark an external gate complete from a local test or assertion. Respect all original ownership, backoff, no-email/no-MathOverflow-post and canonical protocol restrictions in AGENTS.md and HANDOFF.md. Do not push unrelated work or fabricate reviews. A third-party award and payment are separate from the site score.

## Gate status

### Shared infrastructure and final audit

- [x] **A01 — Private GitHub archive exists and is readable** (pass). Preserve existing archive and use namespaced checkpoint branches.
  - Required evidence: Private repo, immutable commit/tree, confirmed byte hash and remote readback.
  - Present evidence: [audit/completion-audit-20261202.json](audit/completion-audit-20261202.json), [audit/remote-bundle-readback.json](audit/remote-bundle-readback.json)
- [x] **A02 — Recoverable archive restores with complete manifest** (pass). Run bootstrap only for a new clone or changed archive; do not repeat unchanged checks.
  - Required evidence: Git fsck, exact recovered commit, full manifest coverage, successful and negative tests.
  - Present evidence: [audit/recovery-verification.json](audit/recovery-verification.json), [audit/recovery-negative-tests.json](audit/recovery-negative-tests.json), [audit/completion-audit-20261202.json](audit/completion-audit-20261202.json)
- [x] **A03 — Persistent execution handoff and continuation configured** (pass). Use single existing schedule; sync progress with successor; no duplicate task.
  - Required evidence: Actionable runbook and enabled existing continuation; actual original workspace access is a separate gate.
  - Present evidence: [AGENTS.md](AGENTS.md), [EXECUTE_NEXT.md](EXECUTE_NEXT.md), [HANDOFF.md](HANDOFF.md), [audit/completion-audit-20261202.json](audit/completion-audit-20261202.json)
- [ ] **A04 — Live ownership and exclusive writer re-established** (blocked). Recover original SESSION.json and coordinator, or arrange explicit collision-free ownership transfer. No shared GitHub mutations before this.
  - Required evidence: Current original root/agent status or explicit exclusive transfer, current protocol/CONTROL and latest backoff receipt; sole coordinator confirmed. No expired-lease assumption.
  - Present evidence: [MISSING_ARTIFACTS.md](MISSING_ARTIFACTS.md), [audit/completion-audit-20261202.json](audit/completion-audit-20261202.json)
- [ ] **A05 — Pinned Lean/checker execution environment available** (blocked). Restore original pinned runtime or prepare authorized clean runtime against current canonical pins. No HOME/shared cache mutation.
  - Required evidence: Actual Lean version, exact canonical dependency/tool pins, clean isolated workspace and usable checker/cache.
  - Present evidence: [STATUS.json](STATUS.json), [audit/completion-audit-20261202.json](audit/completion-audit-20261202.json)

### Suranyi matrix inequality

- [x] **S01 — Exact source proposition and complete mathematical witness** (pass). Preserve the known m=8,N=2 witness; no optional strengthening.
  - Required evidence: Exact Conjecture 3, complex Hermitian PSD domain, ordered product and all quantifiers; full explicit contradiction.
  - Present evidence: [research/suranyi/COUNTEREXAMPLE.md](research/suranyi/COUNTEREXAMPLE.md), [audit/source-and-routing-20261202.md](audit/source-and-routing-20261202.md)
- [x] **S02 — Independent exact arithmetic replay** (pass). No repeated arithmetic unless source or witness changes.
  - Required evidence: Exact PSD justification, dense and closed-form arithmetic agree; violation 51,233,976.
  - Present evidence: [audit/suranyi-exact-replay.json](audit/suranyi-exact-replay.json), [research/suranyi/verify_archived_witness.py](research/suranyi/verify_archived_witness.py), [audit/completion-audit-20261202.json](audit/completion-audit-20261202.json)
- [ ] **S03 — Recover frozen original formal packet or authorized reconstruction** (blocked). Export from original root with tools/recover_suranyi_handoff.py; if irrecoverable, reconstruct under exclusive ownership; never edit frozen bytes.
  - Required evidence: Original 19 files/33303 bytes with recorded hashes, original commit f555b9fef6b3149c18a547af40fcb446bf20dc3f, statement/proof, audit, certificate, raw checker verdict and reviews; or explicitly labeled fresh reconstruction with new verification.
  - Present evidence: [MISSING_ARTIFACTS.md](MISSING_ARTIFACTS.md), [audit/completion-audit-20261202.json](audit/completion-audit-20261202.json)
- [ ] **S04 — Complete formal source-faithfulness and independent review** (historical pass). Recover original independent Audit.lean and logs or re-audit fresh reconstructed files.
  - Required evidence: Actual source bytes; independent restatement of full quantified target, type equality, exact proof/certificate review, attribution and novelty check.
  - Present evidence: [MISSING_ARTIFACTS.md](MISSING_ARTIFACTS.md), [HANDOFF.md](HANDOFF.md)
- [ ] **S05 — Full Lean kernel and axiom verification** (historical pass). Accept historical receipts only after byte/pin recovery; rebuild if bytes/pins changed. Do not count auxiliary theorems.
  - Required evidence: Ordinary and strict exact pinned builds of full disproof; exit 0; actual imported exact target/axiom audit; no sorryAx, native_decide or custom axioms; hashes bind receipts to proof.
  - Present evidence: [MISSING_ARTIFACTS.md](MISSING_ARTIFACTS.md), [STATUS.json](STATUS.json)
- [ ] **S06 — Unmodified local reference checker acceptance** (historical pass). Recover prior raw receipt; repeat only if proof/statement/checker changed. Draft pass is not CI.
  - Required evidence: Raw accepted checker verdict and trusted nonce audit against actual faithful statement and proof; note whether draft or official statement.
  - Present evidence: [MISSING_ARTIFACTS.md](MISSING_ARTIFACTS.md), [STATUS.json](STATUS.json)
- [ ] **S07 — Authorized canonical curation/registration** (pending). Use sole writer; preserve honest solved status; no stale open proposal, fake ID, self-approval or unauthorized messages.
  - Required evidence: Fresh canonical duplicate/novelty checks and actual maintainer-approved route for already-resolved unregistered target; official statement or approved alternative accepted by canonical maintainers.
  - Present evidence: [audit/source-and-routing-20261202.md](audit/source-and-routing-20261202.md), [audit/completion-audit-20261202.json](audit/completion-audit-20261202.json)
- [ ] **S08 — Reviewable immutable publication and canonical full-result PR** (pending). Coordinator publishes only permitted paths; no mixed root push, duplicate PR or early submission. Record fork PR separately.
  - Required evidence: Allowlisted complete research packet on fenced branch, immutable public proof link where permitted, actual canonical PR URL and exact head; allowed current submission route.
  - Present evidence: None yet.
- [ ] **S09 — Official CI exact-target proof acceptance** (pending). Address legitimate failures/reviews with source-bound receipts; recheck changed head.
  - Required evidence: Official per-file accepted verdict tied to current submitted head, exact statement and proof; no unreviewed changes.
  - Present evidence: None yet.
- [ ] **S10 — Canonical full-result merge and credited resolution** (pending). Read back official merge and target file; fork/private merge or statement-only merge cannot pass.
  - Required evidence: Canonical repository PR merged=true, actual merge commit and matching proof/credited resolution on canonical main.
  - Present evidence: None yet.
- [ ] **S11 — Prize disposition documented** (pending). No verified offer known. Do not invent a claim; pursue only legitimate established entitlement.
  - Required evidence: Current primary-source prize terms or reasoned documented absence of verified offer; if eligible, issuer-approved claim, adjudication and payout evidence.
  - Present evidence: [PRIZE_AND_ACCEPTANCE.md](PRIZE_AND_ACCEPTANCE.md)

### Shallit GBP 50 Hankel problem

- [x] **H01 — Exact source and published GBP 50 offer** (pass). Preserve original coding and published amount; offer is not current eligibility or award.
  - Required evidence: Original slide 32 matrix definition, slide 35 exact morphism and Problem 9 offer; current author-page distinction from Problem 8.
  - Present evidence: [audit/completion-audit-20261202.json](audit/completion-audit-20261202.json), [audit/source-and-routing-20261202.md](audit/source-and-routing-20261202.md)
- [ ] **H02 — Recover latest full Shallit research/checkpoint** (blocked). Retrieve original checkpoint and current owner notes before resuming central deductions. Earlier 45-file archive is not latest full checkpoint.
  - Required evidence: Original e18c819428c480ecf0e5b8029b154f3253595bfc, 1208 files/428 source bindings, source manifest and latest ownership/task state; or documented exclusive handoff using available evidence.
  - Present evidence: [MISSING_ARTIFACTS.md](MISSING_ARTIFACTS.md), [audit/completion-audit-20261202.json](audit/completion-audit-20261202.json)
- [ ] **H03 — Complete proof or genuine exact counterexample** (blocked). Under exclusive ownership attack critical extra row and D|g^2/integral predictor frontier; one exact original singular witness suffices. Do not extend generic finite sweeps.
  - Required evidence: Proof for every k>=0,n>=1, or actual original-coding nonzero integer kernel of singular H_n(k), not modular zero/recoding/auxiliary classifier.
  - Present evidence: [HANDOFF.md](HANDOFF.md), [MISSING_ARTIFACTS.md](MISSING_ARTIFACTS.md)
- [ ] **H04 — Independent full mathematical and source review** (pending). Use separate reviewer; verify least-singular-order and square/overlap dependencies if that route is used.
  - Required evidence: Complete review of all proof dependencies or exact witness replay; primary source correspondence, novelty and honest authorship; no hidden hypothesis.
  - Present evidence: None yet.
- [ ] **H05 — Full source-faithful Lean verification** (pending). Reuse verified auxiliary files only when exact bytes/pins match; do not equate auxiliary proofs to solution.
  - Required evidence: Full AllNonzero theorem or negation with exact source type; strict pinned build, independent imported audit and admissible axioms; no sorryAx/native_decide/custom axioms.
  - Present evidence: None yet.
- [ ] **H06 — Unmodified local reference checker acceptance** (pending). Run applicable checker with actual proof; no fabricated or inherited receipts.
  - Required evidence: Raw accepted checker verdict bound to full exact target, statement, proof and pins.
  - Present evidence: None yet.
- [ ] **H07 — Valid canonical registration/statement** (pending). Coordinator checks current protocol. Do not reopen old proposal if problem now resolved. Registration may run in parallel with proof.
  - Required evidence: Fresh no-duplicate/current-open check; permitted proposal route if still open, genuine independent approvals and review window, accepted faithful Lean statement; if solved before registration, honest curation instead.
  - Present evidence: [audit/completion-audit-20261202.json](audit/completion-audit-20261202.json)
- [ ] **H08 — Reviewable canonical full-result submission** (pending). Submit through authorized canonical procedure and current batch/queue rules; do not double submit.
  - Required evidence: Complete result PR URL, exact head and allowed lease/route, only intended files, immutable proof links.
  - Present evidence: None yet.
- [ ] **H09 — Official CI and reviewer acceptance** (pending). If proof or statement changes, reopen affected verification gates.
  - Required evidence: Official full proof checker accepted per file and head, legitimate review concerns answered.
  - Present evidence: None yet.
- [ ] **H10 — Canonical full-result merge and credited resolution** (pending). Read back merged proof and official status; no fork or private merge substitution.
  - Required evidence: Canonical PR merged=true, actual merge SHA and exact proof on canonical main; credited resolution.
  - Present evidence: None yet.
- [ ] **H11 — Current prize eligibility, novelty and claim route** (pending). Research terms, prepare a claim evidence packet, refresh eligibility at completion. No external emails/posts without required authorization.
  - Required evidence: Current offer validity, exact terms/eligibility, disclosure of AI assistance and contributors, issuer-approved claim process, novelty; not inferred from other prizes.
  - Present evidence: [audit/completion-audit-20261202.json](audit/completion-audit-20261202.json), [PRIZE_AND_ACCEPTANCE.md](PRIZE_AND_ACCEPTANCE.md)
- [ ] **H12 — Legitimate complete-result prize claim submitted** (pending). Obtain any missing external communication authorization; do not claim prize on partial research.
  - Required evidence: Authorized issuer-channel submission with exact source, complete proof, independent review, verification/merge links and attribution; dated submission receipt.
  - Present evidence: None yet.
- [ ] **H13 — Issuer adjudication and award evidence** (pending). Respond to legitimate questions and preserve issuer decision. A denial is not an award.
  - Required evidence: Actual issuer decision, amount/currency and claimant; if legitimately declined, document reason without declaring prize awarded.
  - Present evidence: None yet.
- [ ] **H14 — Payout confirmed or final documented disposition** (pending). Follow issuer instructions; record payout separately and avoid collecting unnecessary financial credentials.
  - Required evidence: Actual payment confirmation if awarded; if no payment is owed, explicit final adjudication/disposition, not fabricated receipt.
  - Present evidence: None yet.

### Final sign-off

- [ ] **Z01 — Both lanes genuinely complete.** Final independent audit of all applicable gates; canonical merged=true for both full results; prize adjudication/payment or explicit documented disposition; all immutable evidence archived; no remaining unresolved blockers. Do not call this complete unless the evidence establishes it.

See [current checkpoint audit](audit/completion-audit-20261202.json) for the actual filesystem, private repository and published prize evidence checked in this turn. The original Lean runtime and live ownership were not recovered; all reported historical formal passes remain open evidence gates. No new public PR, canonical merge or prize claim is asserted.
