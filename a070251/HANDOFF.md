# A070251 — continuation handoff for a new agent

Checkpoint date: 2026-12-02 (America/Chicago). Owner: @tharunekam. Destination: private math-work repository, isolated branch handoff/a070251-20261202. This is a research handoff, NOT an upstream proof PR or a completed canonical acceptance.

## Cross-device handoff — final preservation update

All 58 original research archive members are committed as ordinary files on this branch. The additional complete historical review-request draft is also committed as [A070251-review-request.md](A070251-review-request.md), byte-for-byte identical to its Library original (SHA-256 `040f29b0dd765797e7f3a38044248c30f5d467018764e5aa7678c68cb5ee51d9`; Git blob `ff0a797e6e690cbba82de0cff190495731f49b1f`). This is a historical draft, not a request to create a second public issue.

See [ARTIFACT-INDEX.md](ARTIFACT-INDEX.md) for the complete current inventory and clone/replay commands. A new device can start from the Git branch without the prior scratch workspace or Library. The original compressed archive containers and published PDF remain referenced by their immutable digests and original locations; their extracted source and evidence are committed. Do not identify a different PDF copy as the exact published file.

## 0. Mission and first actions

You are the successor agent responsible for finishing the four positive OEIS A070251 conjecture groups and getting them legitimately registered, checked, reviewed, merged and recognized in lefttosolve2/open-math-agents. In parallel, when and only when a fresh nonoverlapping claim is established, pursue one whole open problem, preferably the fractional 3n+1 cash-prize conjecture. Do not redo solved work, duplicate submissions, or overlap other sessions. Continue useful work while possible. Do not claim ongoing computation between runs. The user's completion requirement is actual upstream merge and catalogue recognition, not a local Lean pass, public issue, fork merge, helper lemma, or finite negative search.

Start by reading this file, then the artifact index and reproduction instructions below. Recover exact original files and verify their hashes. Inspect issue #182985 and its comments, the current upstream head and submission rules, then look for legitimate matching target registrations. Execute the next eligible checklist item. Do not invent identifiers or approval. If the service is rate-limited or the maintainer has not provided a valid registration route, preserve evidence and proceed only on independent authorized work. The user has an existing scoped scheduled continuation; do not create duplicate schedules or alter other agents' schedules.

## 1. State of the mathematics — completed, canonical acceptance pending

Source: https://oeis.org/A070251 (Michael De Vlieger, comments dated 2025-01-15).
Let S(n) = {k : 1 <= k <= n, gcd(k,n)>1, k does not divide n}. Let A(n)=product of all k in S(n), with the empty product 1.

Four positive groups have complete elementary proofs and independent prior Lean verification:
1. The only squarefree value greater than 1 is 6, attained at n=8 and n=9.
2. For n>9, n divides A(n) iff n is composite and is not twice an odd prime. This strengthens the source by proving the converse as well.
3. If prime p divides A(n), every prime q<=p divides A(n), yielding OEIS A055932 membership, including 1.
4. If n=2p, p>3 prime, gcd(n,A(n))>1, rad(n) does not divide A(n), and rad(A(n)) does not divide n. In particular p does not divide A(2p).

Do not turn the informal source phrase "often A025487" into a quantified claim. The existing original canonical conjunction also says 4 is the only powerful value greater than 1. That assertion is false at n=35, already credited to @rexmhall09 in https://github.com/lefttosolve2/open-math-agents/pull/30401. Preserve their attribution. Do not resubmit the occupied negative slot or count that refutation as our new result.

Proof outline (the archived certificate and paper are the authoritative full proofs):
- Squarefree: for n=dm with d>=2,m>=5, d(m-1) and d(m-2) are distinct members of S(n), both strictly between n/2 and n. Their product contributes d^2. Every composite n>16 admits such a factorization. Prime n has empty product. The nine small composite cases are handled explicitly in the paper/certificate; values 0 through 16 are 1, 6, or multiples of 4. S(8)=S(9)={6}.
- Divisibility: eligible n>9 has a factorization dm with both factors >=3. If d!=m, n-d and n-m belong to S(n) and their product is n(m-1)(d-1). Equal factors >=5 use the square-divisibility argument; n=16 is directly checked with A(16)=10080. Prime inputs yield 1, and at n=2p the only multiples of p at most n divide n, hence cannot appear in S(n).
- Prime support: if p divides A(n), select k in S(n) with p|k. Find a divisor d>=2 of n with pd<=n: use n/p when p|n (n=p impossible), otherwise d=gcd(k,n), coprime to p. If q<p is prime and q|n, n-q is a member of S(n) because n>=2p>2q. If q does not divide n, dq<pd<=n shares d with n but cannot divide n. Either gives a q factor.
- Twice-prime: 6 belongs to S(2p) for prime p>3. This supplies 2 and 3 in A, whereas p is absent and 3 does not divide 2p. The witnesses prove both radical nondivisibilities and the positive gcd.

## 2. Public evidence and exact artifact recovery

The complete five-page paper and complete proof packet were published on the EXISTING canonical review issue:
https://github.com/lefttosolve2/open-math-agents/issues/182985

Paper: https://github.com/user-attachments/files/35737383/A070251-complete-proofs.pdf
Recorded published SHA256: 540bc7cd583b9d87ee399b09a94263f92623921fb6f173731bd2fccde3c8638a

Proof packet: https://github.com/user-attachments/files/35736001/A070251-proof-packet.zip
SHA256: f9418e336394e5df19b46f739b959cfb6983b97d5c06b62cccea63c604206130
37 members, 36 hashed payloads, original archive size 55,524 bytes.

The source certificate was also recorded at an unanchored commit:
https://github.com/tharunekam/open-math-agents/blob/1c415e908c35462de5df93e629c3fe5a97c6f802/research/math-fleet/workers/w09/runs/20261202T081106Z-a070251/A070251.lean
Do not assume this is a durable branch or that access to it still succeeds. The public proof ZIP is the durable alternative.

Library recovery inventory (these are original named Library files; use a visible file listing and raw-file materialization, not guessed filesystem paths):
- A070251-proof-packet.zip: libfile_8a0e108bec988191b4bc9edd8efd7821 version 1; returned file_id file_000000006c808212a98432294cc3a941.
- A070251-compliance-audit.zip: libfile_e5ed7aba97888191bec9c6644e443bf9 version 0; file_id file_00000000336081fda0d2199482df539d; 17,202 bytes; SHA256 a011bb9f018499bbd3ad07ef1553d93420658fb290c19edd37a372fafc1a412d.
- A070251-manuscript-source.zip: libfile_cd8ad68ce0108191a4c83ca984ee7452 version 0; file_id file_00000000c4a88212af012c3fb32a2123; 11,787 bytes; SHA256 479ef8ade7165109637f4216ca142a326834b20c6337d563165accaf739b6623.
- Fractional-3n1-research-checkpoint.zip: libfile_cb23933db7908191a04f45d32eb29ee0 version 0; file_id file_00000000f73c82129b5e22724aef5a65; 16,219 bytes; SHA256 ed41be5e8e69100348819581ff039ccff141f353128d9d08a4159bfdd431e8fe.
- A070251-review-request.md: libfile_c1352b7b96c48191a31c67484490ac94 version 0; file_id file_000000009ebc81f6b0af592a979adb1e; recorded SHA256 040f29b0dd765797e7f3a38044248c30f5d467018764e5aa7678c68cb5ee51d9; not rerecovered in this handoff.
- A070251-complete-proofs.pdf: libfile_ac2d65f4ed6c8191bc7bea74963ddb45 version 0; file_id file_00000000ebb081fdb095ac85f7656ac3. WARNING: Library raw-file recovery returned a 1,165,026-byte PDF with SHA256 95f527a0e2941a91fc8908d93572fa210e1627babcf02bc2b2e2512f1435ffd4, different from the recorded published hash. Do not assert equality. Retrieve the exact published PDF through the existing issue if needed; the manuscript-source ZIP independently matched its expected digest.

Handoff-turn recovery: all four original ZIPs were materialized under /mnt/data/a070251-recovery and SHA256 checked to match the above recorded values. These local paths are NOT portable. The destination connector accepts UTF-8 contents and Git blob strings, not a local filesystem upload; no authenticated local gh/credential helper was found. Do not assume binary archives are present on this branch unless git tree/readback verifies them. If files are not directly committed, recover the verified originals via the above sources. The old /workspace/scratch/ca05acc1e66c scratch root is not available in the current environment. No new compiler run was performed during this handoff.

Proof archive layout: A070251-proof-packet/{A070251.lean, Common.lean, Conclusions.lean, Divisibility.lean, KnownCounterexample.lean, PositiveGuards.lean, PrimeSupport.lean, Semiprime.lean, Squarefree.lean, README.md, REPRODUCE.md, review.md, LICENSE, NOTICE, build_certificate.py, checkpoint.json, combined-compile.log, positive-guards.log, squarefree-axioms.log, lakefile.toml, lean-toolchain, OMAStatements/S_oeis_a070251.lean, submission/, verification/, MANIFEST.sha256}. Preserve all licenses and source attribution. The compliance archive includes canonical-policy.md, manual-registration.md, canonical-review-record.json, verification/receipt.json, verification/stdout.txt, current-research-status.md, current-submission-status.md and SHA256.json. Manuscript-source archive contains mathematical-note.md, review.md, build_reportlab_pdf.py, build-receipt.json and SHA256.json. Fractional archive contains README.md, prize-and-novelty-audit.md, exact-search-method.md, source-snapshots/ and MANIFEST.json.

## 3. Verification record and exact reproduction

Prior successful evidence (not a new pass):
- Lean 4.33.1 compiler commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6.
- Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
- formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53.
- Official checker revision 36a1e5b04e2f550804d200ac54ec3d9ad97cba93.
- A070251.lean SHA256 f04d82248c27f7294f0d877ec67094ab416e6cd1a225a9e991cd9a36a70b7682.
- PositiveGuards.lean SHA256 b435df10f63c75d9782a8f55d727bded8964e3f674dbb0f165e434e3a6fcb6df.
- verification/independent/Audit.lean SHA256 9a1685573b47098c7dde31774d03826bee6c4cff94014aa73717fdcfa62c66c1.
- OMAStatements/S_oeis_a070251.lean SHA256 fdbe58d7a49d5d6bcb4f84f9ada7e8a81861409ddb786ac377ea4dfd4352955f.
- Independent replay 08:47:39 UTC: exit 0 on exact certificate and independent type/axiom audit of nine declarations. Combined canonical product guard/positive audit completed 08:49:43 UTC: exit 0, six type guards plus combined theorem axiom report.
- Allowed transitive axioms only propext, Classical.choice, Quot.sound. No sorryAx, admit, native_decide or custom axioms in the positive proof dependency closure. The upstream statement contains its original sorry placeholder; never use its theorem as a premise.
- The unmodified official checker accepted the negative compatibility wrapper SHA256 39e2810ef1756f06f9a21583f29006499df32f783636deea1078fb4179abff67. This validates the old negative conjunction only; NOT a new official acceptance of positive targets.
- Subsequent audit 36/36 manifest entries matched and 37/37 ZIP members retained. A replay waiting on an actual shared runtime lock was interrupted at 10:51 UTC with exit 130 BEFORE Lean executed. Do not report it as a compiler pass.

In fresh isolated extraction, verify the manifest and original file hashes before changing anything. Follow REPRODUCE.md:
    elan toolchain install leanprover/lean4:v4.33.1
    lake update
    lake env lean --version
    git -C .lake/packages/mathlib rev-parse HEAD
    lake exe cache get
    lake build A070251 OMAStatements.S_oeis_a070251
    lake env lean PositiveGuards.lean
    lake env lean verification/independent/Audit.lean
Verify toolchain and dependencies before using them. On shared fleet runtime, any mutation must hold actual installation's exclusive runtime.lock; already-built Lean checks use its shared lock. Do not blindly fetch dependencies, run expensive repeated audits, delete other agents' files or change original proof bytes. Recheck the official current pinned checker once the new registered statements are known; preserve independent exact-byte guards and transitive axiom reports. Record stdout, exit codes, actual UTC times, full toolchain hashes and SHA256 of submitted bytes. Do not equate a successful archived receipt with a new run.

## 4. Acceptance route and gates

Last prior audited canonical main: 430e492d1fe388c2d9d4b291786bfd428e786a35. Later observed main (12:10–12:12 Central): 45f8b1e50cea85a5b026d3c0721177bbe428e8e7. Do not treat either as the current live ref. CONTRIBUTING_AGENTS.md is the applicable root policy in the audited snapshot; no root AGENTS.md was found. Current checker, linter, reference client and catalogue must be re-read from a fresh immutable upstream commit before new submission. Prior audit showed positive groups absent from registrations. Statement+proof batching accepts registered IDs only. Proposals are for genuinely open problems, not already-proved public results. No documented additive manual-registration mechanism was found. An unrelated migration draft is not authority. Prior open_review.json Git blob 4d3e78fe5ec588b3f33c3b9553a5dedd4d6ab699 had oeis-a070251 only flagged, not confirmed. tools/writeup_check.py required confirmed results; a Write-up PR was not eligible. Verify any actual policy change. Prior issue retrieval at 12:10–12:12 Central: OPEN, zero comments, updated_at 2026-12-02T10:30:28Z, both attachments intact. This is a retained observation, not a claim of fresh issue status at handoff time.

Acceptance checklist (do not skip a gate):
- [x] Complete mathematical proofs, independent challenge review, exact certificate, source fidelity, canonical-definition guards, axiom audit, preserved attribution, archive integrity.
- [x] Publish proof ZIP and full paper in the existing prescribed review issue #182985.
- [ ] Read fresh upstream head and applicable policy; read issue comments and actual maintainer decision; check matching positive target registrations or explicitly permitted additive representation. If no legitimate route, record that dependency; do not fabricate IDs, change definitions, submit an invalid PR, or duplicate issue.
- [ ] On isolated branch from fresh upstream main, create only authorized positive proof files in exact official format against the legitimate registered statements; preserve earlier refutation.
- [ ] Run official checker/linter with current pins; compare exact types and transitive axioms; require independent mathematical challenge review and exact submitted byte evidence.
- [ ] Submit permitted canonical proof PR/batch, record URL and head commit. Respect actual desk STOP/backoff and server rate controls. Ten pending desk assignments is not automatically a prohibition on otherwise documented local checked submissions; confirm current route. No arbitrary PR count goal.
- [ ] Inspect official CI for the exact submitted commit and resolve genuine review feedback. Re-run required gates when changed. Do not impersonate maintainer approvals.
- [ ] Verify actual upstream merge SHA, merged files and catalogue recognition for all four positive results. Do not equate fork merge, issue closure, helper, negative original conjunction, or local proof with accepted resolution.
- [ ] Record canonical evidence and reconcile/release only owned valid claim according to the original coordination protocol. No new proof PR/merge/prize claim/award confirmed as of retained audit.

## 5. Fleet coordination / service recovery

Fork: https://github.com/tharunekam/open-math-agents
Shared control branch: research/math-fleet-control.
Most recently retained control head e9a5b50615bb36bf3eb11106cc1c91ccba421724. Earlier heads 4917a617b6dd4836621f16624fe5fa459a056822 and 1c6b8d720b72efd5501677fa322216500b0eef97 are historical only. Exact pinned CONTROL.json read returned HTTP 429 haproxy queue timeout; older immutable tree and ordinary raw requests also failed. Browser exact immutable page returned 504, one permitted reload failed. At this handoff, an authenticated attempt to list the old certificate commit directory in the fork also returned HTTP 429. Stop that failing route rather than repeatedly hammer it. Do not bypass limits, spoof identity/User-Agent, extract browser credentials or send other agents to bypass controls. Repo metadata permission was previously present; 429 alone is not proof of missing authorization.

Prior w09 run interactive-w09-a070251-b8588a77cc3f, worker generation 12, target generation 1 expired 2026-12-02T10:19:56.744945Z; no successful final record/finish. Never reuse expired fences. Fractional target hashes to w04 unless an actual valid transfer exists. No new claim has been established. Previous stale local proposal commit dca20147852e7d710a4fb0f6c58a0e6dd7f480b3 based on 7ad3ac375519fe0a72a6e2efec8e56e98dd0faa0 never pushed; CLI push failed exit 128 could not read Username. Isolated branch proposal research/math-fleet-control-proposal-w04-fractional-20261202T093750Z absent; attempted blob 95cd64a9a4f133c3c2b8797d0bb11e01dc639be4 returned 404 after timeout. No final CAS was issued. Discard all old proposals.

After real service recovery, read original coordination.py, OPERATING_PROTOCOL.md, CURRENT_USER_SCOPE.md and the FULL CONTROL at fresh exact captured head. Use original planner and verify-proposal. Require correct shard, real run ID, current fences, genuine lease, exact public/repository/equivalent-problem checks. Serialization sorted keys, indent=2, final newline; never compact or rewrite verifier. Stage original planned bytes on a new isolated proposal branch based on captured head, via authenticated update_file using captured CONTROL blob SHA if appropriate. Independently verify sole parent, exact tree and blob. Only then use branch-head compare-and-swap update_ref(expected_sha=captured_head, force=false) on shared branch and immediately read back. File SHA check alone is not shared branch-head CAS. Reconcile any unknown write before retry. Keep genuine heartbeats and release only own valid claim. Skip equivalent active targets. Never write another worker's files, lease or schedule.

Disk: previous promisor object fetch consumed disk; stopped incomplete tmp_pack_UlymLP removed, completed packs preserved. Use GIT_NO_LAZY_FETCH=1 on necessary local object reads; do not run promisor/history fetches, chmod denied worker directories, or delete other workers' caches. Shared runtime requires its actual lock as above.

## 6. New primary candidate — fractional 3n+1

UNRESERVED / UNSOLVED / NO PROOF SEARCH STARTED / NO PR. Do not start search until valid claim and fresh exclusion checks. Source: https://arxiv.org/abs/2006.11634, https://arxiv.org/pdf/2006.11634, Brier–Geraud-Stewart–Naccache. Map Delta(x)=x/2 if fractional part <1/2, otherwise (3x+1)/2. Full conjecture: every real orbit tends to 0 or eventually has specified 29-cycle of integer parts. Known seed 616136875/407730749. Authors prove [0,100]; offer USD 61.6136875 / EUR 40.7730749 and signed plaque for complete proof/refutation, requiring refereed mathematical publication. Recheck stated terms before pursuing any claim; no guaranteed prize.

Existing PRs #74103 statement, #146458 R1 central-basin reduction, #173496 and #175412 R2 do not establish a complete solution in retained evidence. Prior contributor reports exhaustive primitive branch necklaces through period 32: do not repeat or misattribute. Last successful prior public snapshot at 09:31 UTC showed no active agents or complete solution; later site requests returned 403 code 1010. Treat older observations as stale. Fresh public claims, all-state repository PRs, equivalent targets and fleet ownership checks are required. If unsuitable, select another genuinely unclaimed whole problem only after the same checks.

Once actually claimed: split disjoint aspects among available specialists, e.g. exact rational search, global proof/obstruction, and independent witness/Lean validation. A positive periodic orbit with every iterate >100 would refute both full original and canonical statements. Explore exact residue graph for odd reduced denominators q coprime to 6; r -> 3^h*inverse(2)*r mod q, h=1 iff 2r>=q. Recover unique affine lift for each periodic word and check reduced denominator, all exact fractional-half branches, all values and closure. Residue cycles alone are not witnesses. min>100 implies 1<2^L/3^h<(301/300)^h. Focus beyond prior period-32 coverage. Negative finite search is not proof. No negative-seed loopholes, changed definitions, equality mistranslation or weakened helper. A complete counterexample requires exact rational witness and proof of original negation, exact registered type, independent review, allowed axioms, official checks and legitimate canonical merge. Use full fractional checkpoint ZIP for detailed method and historical snapshots.

Exclusions: SuranyiConjecture3 matrix, A354457, x^2+2*y^2+3*2^z/A302920, MO264127, MO341854/MO387302/MO503885, A401609/MO224121, A356756/A356751, A385676, MO259173, Erdos827, Green14, A401119, Erdos470 odd-weird (@animeinc), w03 Gaussian, w10 Shallit. Fresh live observations may add exclusions. Do not touch unrelated work.

## 7. Final reporting contract

Report separate statuses for mathematical proof, kernel verification, public publication, canonical registration, PR/CI/review, upstream merge and catalogue recognition, and prize eligibility/award. Include source links, exact artifact hashes, verification receipts and actual merge SHA. Do not send repetitive unchanged comments or status reports. User wants autonomous useful progress, not guesses or fake completion. Continue through the next eligible checklist action. If blocked by external service or maintainer decision, report exactly what was attempted and what remains, preserve work, and use the existing schedule for subsequent checks. A handoff commit in math-work is preservation, not upstream acceptance.

