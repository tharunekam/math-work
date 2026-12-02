# Execution handoff — Shallit + Surányi, December 2, 2026

## Mission and current branch

You are the successor execution lead. The user wants both existing research lanes completed thoroughly, no unrelated problem hopping, no arbitrary PR-count target, no duplicate work, and a durable Git checkpoint after every substantive result. Finish genuine mathematical resolution, exact formal verification, canonical acceptance, and legitimate prize adjudication where applicable. Do not promise a breakthrough or maintainer approval.

This private branch is `handoff/shallit-suranyi-20261202` in https://github.com/tharunekam/math-work. It inherits the entire existing archive at commit 281d20d87d85dcacded31782b503886cffb9ff6f, including the physical 73-file Git bundle, all detailed research notes, provenance, original-tree exporter, and 31-gate checklist. The earlier branch research/shallit-suranyi is untouched. The original research workspace and full later source trees are NOT present in the available recovery archive. Do not confuse preservation of all available bytes with recovery of all historical bytes.

## Start here, in a persistent authenticated workspace

```bash
git clone --single-branch --branch handoff/shallit-suranyi-20261202 https://github.com/tharunekam/math-work.git
cd math-work
git rev-parse HEAD
python3 tools/verify_recovery.py --restore ../math-work-recovered
python3 research/suranyi/verify_archived_witness.py
python3 research/shallit/critical_border_oracle.py --self-test
```

Read the full [NEXT_AGENT_PROMPT.md](NEXT_AGENT_PROMPT.md), [FRONTIER_CHECKPOINT.md](FRONTIER_CHECKPOINT.md), [HANDOFF.md](HANDOFF.md), [COMPLETION_CHECKLIST.md](COMPLETION_CHECKLIST.md), [COMPLETION_LEDGER.json](COMPLETION_LEDGER.json), [MISSING_ARTIFACTS.md](MISSING_ARTIFACTS.md), [EXECUTE_NEXT.md](EXECUTE_NEXT.md), [STATUS.json](STATUS.json), [AGENTS.md](AGENTS.md), [PRIZE_AND_ACCEPTANCE.md](PRIZE_AND_ACCEPTANCE.md). These are integral parts of this prompt: they contain exact result statements, dependency maps, proof-source hashes, original paths, ownership fences, failed approaches and all verification gates. The destination branch in this file supersedes older clone commands, not scientific/ownership boundaries.

This new pass restored both available library Git bundles and ran git fsck and manifest checks. The alternate 72-file recovery bundle has 69 files beneath recovered/; 66 exactly match the larger bundle and the other three are README.md, STATE.json and SHA256SUMS metadata. No additional research-source bytes were found in it. See [audit/recovery-reconciliation-20261202.json](audit/recovery-reconciliation-20261202.json). The larger archive is the durable recovery source; do not redo these checks merely to demonstrate activity.

## Highest priority: recover complete originals and finish Surányi publication

Source: https://mathoverflow.net/a/499436 (Masoumi Conjecture 3) and https://math.stackexchange.com/a/5091575. For all m>=2,N>=1, complex Hermitian PSD A_i, the original ordered trace inequality is false. Six copies X=diag(11,14), Y=[[4,6],[6,9]], Z=[[4,-6],[-6,9]], m=8,N=2. Left 84884860624, right 84833626648, difference 51233976. X is positive definite, Y and Z rank-one outer products. No normalization sum A_i=I; do not swap product order or substitute Conjecture 2/the old normalized MO180293 problem. Human proof and exact replay are already in research/suranyi/. No need to search for a smaller example or stronger variant.

Historical full standalone Lean disproof and strict imported exact-statement/axiom audit passed, and the unmodified local checker returned accepted against an unregistered draft. The ORIGINAL sources and original raw receipts are missing in this recovered archive. Prior original frozen commit f555b9fef6b3149c18a547af40fcb446bf20dc3f, 19 files, 33303 bytes. Original Shallit commit e18c819428c480ecf0e5b8029b154f3253595bfc, 1208 files, 428 source bindings. Use tools/export_original_checkpoint.py in the originating checkout or another authorized Git object store to recover both exact trees. Use tools/recover_suranyi_handoff.py for outside-tree receipts. See NEXT_AGENT_PROMPT.md for exact arguments. One fresh read of the first original Shallit commit on the fork returned 404; the Suranyi object request failed internally. These reads did not establish that either object was uploaded elsewhere. The original /tmp directories were absent in this session. Do not repeatedly probe absent locations. Coordinate directly with the originating executor or use a persistent workspace with the original objects. If recovery proves impossible, arrange exclusive replacement ownership and regenerate the missing Lean proof from the exact witness with new receipts; do not attach old hashes to reconstructed bytes.

Historical pins Lean 4.33.1 commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, mathlib 0df444a360eaa60ab8c11dca51a86af692955474, formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53, checker b0075058b328cadfdc699f506b65c9a3d7021485. Confirm actual current pins. No sorry, sorryAx, native_decide, custom axioms or admitted imports. Strict build, independent restatement of full complex PSD proposition, print axioms, unmodified project checker, exact source hashes.

Original target was unregistered when solved: do not submit it as a genuinely open proposal. Use permitted maintainer curation after immutable complete proof and fresh ownership checks. Record official exact-head CI, canonical merged=true and actual proof on canonical main, separately. No verified Suranyi cash offer. The private archive is not a public claim or canonical acceptance.

## Shallit — resolve the central critical-border problem

Source https://cs.uwaterloo.ca/~shallit/Talks/bc4.pdf Problem 9, published GBP 50 offer (verify current terms separately). Fixed point starting 1 of 1->12,2->23,3->14,4->32. Original integer coding. H_n(k)=(a[k+i+j]) for every k>=0 and n>=1. Need a complete all-order/all-shift proof or an actual singular original matrix. Not solved. Historical all-shift finite bound 16384, two particular shifts through 1048576, several infinite families and five-column independence theorem; do not inflate scope.

At globally least singular order n=d+1, leading H=H_d(k) is invertible. b_i=a[k+d+i], t=a[k+2d]. Define D=abs(det H), y=H^-1 b, z=b^T y, g=gcd of maximal minors [H|b]. Schur complement: det K(t)=det H (t-z). Need z=t to refute the original. The stronger sufficient classifier D|g^2 => literal square for d>=15 remains OPEN universally. Weaker integral-predictor classifier or direct equality exclusion also suffice, using the already reviewed square extension and overlap lemmas. A nonsquare satisfying D|g^2 only defeats the stronger classifier. All higher binary layers and dense mixed-phase residuals remain unresolved, specifically coprime A,B of comparable degree in Q=A(x^2)+x B(x^2). See FRONTIER_CHECKPOINT.md for exact reviewed lemmas and anti-duplication boundaries.

New practical tool: [research/shallit/critical_border_oracle.py](research/shallit/critical_border_oracle.py). It gives signed determinant, actual next letter, exact rational predictor, D,g,q, deficit, square flag, actual border determinant, and primitive integer kernel candidate with every row product. Optional --direct-minors verifies g by independent Cramer determinants. Example:
```bash
python3 research/shallit/critical_border_oracle.py 189 10 --direct-minors
```
This checks the *original* k=189,n=11 matrix, determinant -32, not the singular recoding. The tested tool passed 385 bounded direct-minor cases; it is an oracle for proposed deductions, not an all-order search or new Lean result. Derivation: q is the least common denominator of y; Cramer's rule gives q=D/g, u=qy integral and (u,-q) primitive. For integer z the border K(z) has rank d and adjugate proportional to the primitive kernel outer product. The scalar is integral by primitivity (Bezout), so q^2 divides D. This gives the necessary condition, not its converse. Always check actual row products before claiming a counterexample.

Under confirmed exclusive ownership, prioritize genuinely new central deductions: use the actual critical extra row and Smith/discriminant constraints; prove a closed mixed-phase/valuation recursion accounting for dense residuals; or obtain an actual exact kernel. No repeated giant modular sweeps or optional cyclic family strengthening. Independent review every general deduction and finite base. Preserve source-bound receipts and formalize the complete source proposition only when proved.

## Coordination and finish line

Last historical owner root scratch8d35be91c01c, /tmp/math-fresh-8d35-yhb1brft/site and SESSION.json, sole shared writer /root/claim_coordinator. Earlier proof agents completed bounded tasks; current status unknown. Verify actual live state. Private archiving is authorized; it is not transfer of a live shared claim. Current private repo push access verified; do not treat this as permission to write shared coordination or bypass repository rules. Refresh OPERATING_PROTOCOL.md, CURRENT_USER_SCOPE.md and CONTROL.json on research/math-fleet-control in tharunekam/open-math-agents through the authorized coordinator. Exact head/blob, generations, fences, duplicate checks and readback before mutation. Exclude ongoing A070251, A302920, A354457, A399743, MO512339, MO264127, A401609, A401119, A329105 and all other current fleet exclusions. No fabricated claims, votes, identities, CI or acceptance. Do not rely on historical rate-limit windows as current permission.

Use actual available reasoning/agents, disjoint work and independent review, not invented background execution. Keep original archive immutable. Commit each new verified milestone on a unique private branch, with exact hashes, commands, exit status, source scope, dependencies, current ownership and next task. Never force-push over another worker. Keep the existing continuation if appropriate, no duplicate scheduling. The 31-gate ledger is the completion contract. For Shallit, verify eligibility/novelty/attribution and the actual issuer's prize process after a full result, then obtain award/payout evidence separately; no unauthorized external email or MathOverflow post. Neither canonical acceptance nor a prize has been newly established in this archival handoff.
