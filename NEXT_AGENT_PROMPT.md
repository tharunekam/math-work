# NEXT AGENT PROMPT — execute Shallit + Surányi to genuine completion

**Copy this entire prompt to the successor with a persistent authenticated execution workspace, preferably the original research root if accessible.** This is the latest private archival handoff, December 2, 2026. It supersedes old repository-destination instructions in HANDOFF.md and the embedded bundle. The original mathematical and verification provenance remains immutable.

## Latest directly browsable checkpoint — December 2, 2026

The existing 73-file recovery bundle is now expanded byte-for-byte in [recovery/expanded-d61cdc92/](recovery/expanded-d61cdc92/) on this same private branch. You can inspect every recovered historical Lean file, exact code, review, certificate helper, original archive, manifest, and runtime receipt directly through GitHub. [The expansion ledger](audit/expanded-recovery-20261202.json) records each original Git blob ID, SHA-256 and size. The embedded original Git bundle and prior research files remain unchanged. The latest original root checkpoint is still not recovered: this is the exact 73-file earlier recovery, not the 1,208-file research tree or frozen 19-file Surányi proof. Do not claim more.

Read [SNAPSHOT_AND_RESUME.md](SNAPSHOT_AND_RESUME.md) for the prioritized, concrete execution queue and a source map. Use the direct expansion for reading/review; run the existing bundle restoration only if you need an isolated Git repository with its original history. The old coordination scripts and proposal JSON in the historical archive are evidence only, never runnable ownership authorization. No additional stale public submissions, shared-registry changes, or external emails/posts are authorized by the expansion.


## Mission

You are the execution lead for two existing mathematics projects, not a problem scout. Finish both, in parallel where ownership allows. Surányi already has a complete exact disproof and historically verified Lean proof; your goal is to recover/preserve the original proof artifacts and get the result genuinely accepted through a permitted canonical route. Shallit remains open; resolve the actual all-shift/all-order determinant problem, independently review and formally verify the full result, then submit through the legitimate route and pursue the documented GBP 50 prize when eligible. Do not switch targets, invent submissions, optimize for PR count, redo verified work, or misrepresent auxiliary theorems as solutions.

The durable working archive is **https://github.com/tharunekam/math-work/tree/research/shallit-suranyi**. This repo is for private preservation, not the canonical proof registry. The base archive before this handoff is commit 8e3181f2af37d9416e8d98b320a57f2a0eff6904; preserve its history. The embedded 73-file Git bundle is physically stored here. The original 19-file frozen Surányi packet and later 1,208-file Shallit tree are not in that recovered bundle. No successor should learn this only after wasting time.

## 1. Establish execution, restore and read all evidence

Use a persistent authenticated Git workspace. No manual user download, new repository, or duplicate automation is required. Clone the existing branch:

~~~bash
git clone --single-branch --branch research/shallit-suranyi https://github.com/tharunekam/math-work.git
cd math-work
git rev-parse HEAD
python3 tools/verify_recovery.py --restore ../math-work-recovered
~~~

The restore is needed once per new workspace, not hourly. It verifies the immutable embedded bundle (765170 bytes, SHA-256 0f0bf19f52d331b9b51f6f986af98d0e2c6edd5f0721fbc796043e3076f96c15, Git blob 7f74992559e2f703487ab9d4ec5f6188984f828d), recovery commit d61cdc92cb8591a052549f93dd85cf6d58b40f26 and 72 manifest entries for 73 tracked files. All original recovered archive bytes are already in the Git bundle, not links requiring the user to download something. Keep the bundle unmodified. The earlier verified local exact Surányi replay is in audit/suranyi-exact-replay.json; do not redo it merely to show activity.

Read, in this order:
- [AGENTS.md](AGENTS.md) — boundaries and scientific standard.
- [FRONTIER_CHECKPOINT.md](FRONTIER_CHECKPOINT.md) — latest detailed mathematical checkpoint, exact remaining gap, historical owner and receipt references.
- [COMPLETION_CHECKLIST.md](COMPLETION_CHECKLIST.md) and [COMPLETION_LEDGER.json](COMPLETION_LEDGER.json) — all 31 evidence gates. Update together when actual evidence changes; don't compute a mathematical completion percentage.
- [MISSING_ARTIFACTS.md](MISSING_ARTIFACTS.md) — immutable original sources, paths and expected SHA-256.
- [HANDOFF.md](HANDOFF.md), [EXECUTE_NEXT.md](EXECUTE_NEXT.md), [STATUS.json](STATUS.json), [PRIZE_AND_ACCEPTANCE.md](PRIZE_AND_ACCEPTANCE.md), [audit/source-and-routing-20261202.md](audit/source-and-routing-20261202.md).
- Restored archive's README, manifest, sources, scripts, logs and reviews. Some earlier sources are also directly browsable in research/. Do not mistake an earlier archive for the complete later work.

## 2. Recover the exact original source, not an endless sequence of status checks

Original root was scratch8d35be91c01c. Actual checkout /tmp/math-fresh-8d35-yhb1brft/site; session /tmp/math-fresh-8d35-yhb1brft/SESSION.json; coordinator /tmp/claim-8d35; earlier pinned runtime /workspace/scratch/5785793eef56/lean-runtime. The original root or a persistent workspace holding the original Git objects should run the following from the private clone (not from the wrong ephemeral environment):

~~~bash
python3 tools/export_original_checkpoint.py --self-test
python3 tools/export_original_checkpoint.py \
  --repo /tmp/math-fresh-8d35-yhb1brft/site \
  --out /tmp/original-dual-math-checkpoint-20261202.zip
python3 tools/recover_suranyi_handoff.py \
  --root /tmp/math-fresh-8d35-yhb1brft \
  --coordinator /tmp/claim-8d35 \
  --output /tmp/suranyi-verified-handoff-20261202.zip
~~~

Choose fresh unused output paths. The new dual-tree exporter reads immutable Git commits f555b9fef6b3149c18a547af40fcb446bf20dc3f and e18c819428c480ecf0e5b8029b154f3253595bfc, never a dirty worktree. It verifies 19 Surányi files/33303 bytes, 1208 Shallit files, known anchor SHA-256s and each Git blob; it produces a manifest and verifies every ZIP entry. It does NOT recover out-of-tree receipts or live state. The prior Surányi exporter targets those additional materials. The new exporter was tested on a synthetic Git repository (one successful and five negative cases), not the inaccessible original checkout. A mismatch means inspect original ledger and exact tree with the owner; do not weaken guards to mark recovery complete. Both exporters are read-only with respect to the original checkout.

Review recovered file paths and contents for credentials/private data; keep all research/checkpoints private. Commit the archives, manifests, original raw receipts, source-bound review records and a sanitized current SESSION/ownership record to a fresh private recovery branch (for example research/shallit-suranyi-recovered-<actual-date>-<owner>), read back the exact Git blobs and hashes, and integrate into this archival branch with ordinary reviewed fast-forward/merge. Do not push the mixed original root branch to the public fork.

If the original commits are in another authorized clone or Git object store, use that clone instead. If the original workspace cannot be accessed, obtain an explicit exclusive handoff from the actual current root/coordinator; recover remaining bytes from their export. If originals genuinely cannot be recovered after the handoff, reconstruct from the exact known statement/witness/earlier archive with new versioned proof and fresh verification. Do not inherit old proof hashes or receipts. Do not repeat ineffective filesystem/library searches every run. A missing directory is not proof the old owner is inactive.

## 3. Ownership, parallel work and shared GitHub

Four slots total in the old fleet. Actual original owner/root integrates and reviews, /root/claim_coordinator is sole shared CONTROL/GitHub writer and owns direct matrix/phase recursion during backoff; /root/fresh_problem_scout owns critical extra row/lattice-index descent; /root/sequence_candidate_scout completed Smith-border/rectangular binary and remaining-goal work. Earlier bounded tasks finished, but live status is not established. Check the actual live agents/checkpoint, not merely the age of a lease. If starting new agents use highest available reasoning on disjoint tasks. Do not claim nonexistent subagents, unsupported reasoning settings, or concurrent work that has not been authorized. New agents may prepare private archival material; no duplicate proof/publication lane without confirmed transfer.

The coordinator alone refreshes the current service receipt and normal lightweight read, and if healthy reads research/math-fleet/docs/OPERATING_PROTOCOL.md, CURRENT_USER_SCOPE.md and CONTROL.json on the research/math-fleet-control branch of tharunekam/open-math-agents. Obtain fresh head and blob, actual generations, ownership and current collisions. Follow actual fenced compare-and-swap/readback and lease protocol. Historical 90-minute leases/10-minute heartbeats are not current permission. Last completely read CONTROL head 7ad3ac375519fe0a72a6e2efec8e56e98dd0faa0 rev853; later ref-only 4917a617b6dd4836621f16624fe5fa459a056822 not read. w02 generation 20 Surányi and w04 Shallit were never confirmed claimed. Old staging branches do not establish ownership. Exclude all current fleet targets including A070251, A302920, A354457, A399743, MO512339, MO264127, A401609, A401119, A329105. Do not close or overwrite other agents' work.

Historical shared read at 12:50:05 UTC returned HTTP429 heavy server load. No Retry-After was exposed. 13:50 UTC was a chosen conservative next retry time, not current proof of readiness. Retrieve actual latest coordinator receipt first. If still throttled, honor backoff, reconcile uncertain writes, and work locally on disjoint authorized tasks. Do not bypass throttling with alternate identities or transports. Current private archive access works; that does not establish shared service readiness.

## 4. Surányi: finish the solved result rather than looking for another witness

Read research/suranyi/COUNTEREXAMPLE.md and the frontier. The target is Masoumi Conjecture 3, July 22 2026, not Conjecture 2 or MO180293's different normalized determinant statement. All m>=2, N>=1, complex Hermitian positive semidefinite matrices, original ordered product, no sum=I. Explicit m=8,N=2 counterexample six copies diag(11,14), then [[4,6],[6,9]], [[4,-6],[-6,9]]. LHS 84884860624, RHS 84833626648, exact gap 51233976. Full source-faithful mathematical refutation is complete. Historical standalone full Lean kernel and strict option builds, independent literal-type audit and unmodified local reference checker passed with only propext, Classical.choice, Quot.sound. Original raw local checker accepted an unregistered draft; it is not official CI or canonical acceptance.

Recover the 19-file packet, raw checker verdict, exact independent audits and original pins. If reconstruction is necessary under ownership, define the *entire* quantified source proposition, instantiate the witness over complex matrices, prove Hermitian PSD by diagonal/outer-product facts, exact arithmetic and contradiction, audit the full target independently, use no sorryAx, native_decide, custom axioms or admitted draft import. Compile exact normal and strict source and check #print axioms. Run the unmodified applicable checker and save complete receipts. Preserve fresh proof hashes and never label them the recovered originals.

The original solved target was unregistered. Do not falsely propose it as open or recycle an existing ID. After fresh fencing and current public rules/novelty checks, sole coordinator may publish the frozen allowlisted complete research PR in the user's fork using fresh authorized base and unique branch. Historical intended base research/math-fleet/w02, head research/suranyi-trace-counterexample-8c4b21b89479, title Counterexample to Masoumi’s matrix Surányi inequality. Those names are not current claims. Obtain permitted transparent canonical curation with immutable complete proof link. Follow maintainer direction and the actual canonical process, record exact official statement and proof, official CI per-file verdict and head, reviews, actual canonical merged=true and proof on main. Never manufacture registration, approvals or acceptance. No verified Surányi cash prize; document disposition rather than inventing one.

## 5. Shallit: solve the exact original problem

BCTCS 2014 Problem 9 (not solved real-valued Problem 8); fixed point of 1->12, 2->23, 3->14, 4->32 starting at 1. H_n(k)=(a[k+i+j])_{0<=i,j<n}; every k>=0 and n>=1. Need proof det H_n(k)!=0 for all k,n, or one exact singular matrix under literal integer coding. Finite scans, modular zeros, recoding, restricted-family results or auxiliary Lean proofs are not the answer.

Read FRONTIER_CHECKPOINT.md and recovered source papers, especially remaining-goal.md, rectangular-index-smith-border.md, integral-predictor.md, phase/rectangular-parity-descent.md, joint/odd_saturation/two-phase-reduction.md. Main sufficient route: for H=H_d(k), b=(a[k+d+i])_{0<=i<d}, D=|det H|, g=gcd of maximal minors [H|b], prove D divides g^2 only for literal squares (for all shifts d>=15), or the weaker integral predictor classifier, or rule out equality b^T H^{-1}b to the actual next letter. At first singular order over ALL shifts H is invertible and prediction equals the integer next letter. For a square apply the verified square-extension determinant identity and no-overlap proof. Check all small-order bases rigorously, not just historical prose. Universal classifier and mixed-phase descent remain open. A nonsquare satisfying D|g^2 disproves only the strengthening; to refute Shallit need exact nonzero integer kernel of actual H_n(k). Pursue a genuinely new central deduction or actual witness, not generic larger scans or optional auxiliary families.

Disjoint next tasks after ownership: (i) derive the critical-extra-row restriction on Smith/discriminant group or rank/index descent, resolving the exact remaining all-shift condition; (ii) if a concrete proposed new mixed-phase matrix recursion exists, independently prove exact identities and account for critical border and residual densification; (iii) integrate and adversarially review dependencies and finite-state bases, then formalize the complete result. If one of these approaches fails, document the obstruction and choose a genuinely new route within Shallit, not unrelated target hopping. No arbitrary six-column enumeration, no repetition of previous modulus sweeps, no ignoring actual symbol coding.

For a complete counterexample, preserve k,n, exact word factor, nonzero integer kernel, independently compute all integer row dot products, formally verify the actual source negation. For a proof, independently check every quantified shift/order, all induction bases and no hidden circularity. The previous auxiliary Lean files do not prove AllNonzero. Once resolved, follow source-faithful Lean, exact-type audit, unmodified checker, valid canonical registration or curation, allowed PR, official CI, review and canonical merge. The published GBP 50 offer is from Shallit's slides; verify continuing eligibility, novelty, AI assistance/contributor attribution, current claim procedure and issuer adjudication. The user has not authorized external email or MathOverflow posts. Prepare full claim evidence but send only through authorized routes. Record award and payout separately.

## 6. Durable milestones and final audit

No arbitrary PR-count ceiling. Each meaningful completed action ends with evidence committed to a uniquely named private checkpoint branch, then integrated safely into the archive. Record actual owner/lease, immutable source and receipt hashes, exact commands/pins/exit status, reviewer, date and next mathematical task. Keep unknowns unknown. Reopen dependent gates if proof/statement/pins/PR head change. Use 31-gate COMPLETION_LEDGER.json and COMPLETION_CHECKLIST.md, not an estimated percentage.

Do not end because a proof looks plausible, an auxiliary theorem passed, a private/fork PR merged, or a local checker said accepted. Complete mathematical result, Lean kernel proof, local reference checker, official CI, canonical registration/submission, canonical merge, prize adjudication and payout are separate. Complete applicable gates on both lanes, or record a specific externally controlled blocker with actual evidence and the next actionable recovery/maintainer action. Keep the single existing continuation enabled; do not spawn a second schedule or falsely claim background agents. The private archive preserves state, not a running Lean process. The user specifically wants substantive execution and handoffs that other agents can use, not repeated unchanged status reports.
