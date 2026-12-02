# Continuation handoff: A070251 and fractional 3n+1
Checkpoint: December 2, 2026. Author: @tharunekam, assisted by ChatGPT.

**Read this file completely, then execute the checklist, not just a status report.** The user wants a complete source-faithful proof or counterexample, independently verified Lean, a valid upstream PR, actual canonical merge and recognition, and any legitimately available prize. The private math-work branch preserves research; it is not a substitute for an upstream merge. Do not force-push or modify other workers' branches. This handoff does not confer a current ownership lease.

## 1. Current state, precisely

A070251: COMPLETE mathematics for four precise positive conjecture groups. Complete standalone Lean certificate, exact canonical-definition guards, independent audit and receipts are in a070251/. Prior compiler pass and successful independent replay on these exact bytes; a later replay was cancelled while waiting on another worker's runtime lock, BEFORE compilation. No fresh compiler pass claimed. Full paper and original proof archive publicly attached to existing upstream issue https://github.com/lefttosolve2/open-math-agents/issues/182985. Latest authenticated fetch in this handoff confirmed OPEN, zero comments, updated 2026-12-02T10:30:28Z, both attachments present. No registered positive-result PR, canonical acceptance or new merge confirmed.

Fractional 3n+1 (arxiv-2006.11634): researched candidate, NOT RESERVED, NOT SOLVED, NO NEW SEARCH EXECUTED, NO PROOF PR. Do not claim novelty for previously reported primitive branch necklaces through length 32 or the known 29-cycle. Read fractional/SEARCH_PLAN.md. Fresh ownership and prior-work checks mandatory before development. Prefer a complete original problem rather than isolated reductions; move on if legitimately occupied.

Other earlier work from this session: MO503885 full finite-group approximate-idempotent probability bound was submitted as upstream PR https://github.com/lefttosolve2/open-math-agents/pull/179759, historical head f403620bf1a20a99985b45b44eb518d46e63532a, proof SHA-256 ff236abdeed6301c822a4e32f252d0c59bfa187d248f7504b77618faa41577a4, local Lean and checker passed. Last-known fork packet 9a12bdb2a76dbf35dd278388cdd7b75348c8aded at research/math-fleet/workers/w09/runs/20261202T0452Z-mo503885-lean/README.md. Do not assume current merge status or reassign this earlier work; another session may be responsible. Check read-only before any action. MO511399 bounded search did not close the problem; no claimed solution. Other sessions' work is excluded below.

## 2. A070251 mathematical result

Define S(n) as the positive k <= n with gcd(k,n)>1 and k not dividing n. A(n) is their product (empty product 1). Source https://oeis.org/A070251, Michael De Vlieger's comments of Jan 15 2025; compare https://oeis.org/A055932.

* Only squarefree value above 1 is 6, with A(8)=A(9)=6.
* For n>9, n divides A(n) iff n is composite and not twice an odd prime.
* If prime p divides A(n), every prime q<=p divides A(n), and the value belongs to A055932 including 1.
* For n=2p, p prime >3, gcd(n,A(n))>1; rad(n) does not divide A(n); rad(A(n)) does not divide n; p does not divide A(n).

Core witness: for n=dm, d>=2,m>=5, d(m-1) and d(m-2) lie between n/2 and n, share d and cannot divide n, so d^2 divides A(n). All composite n>16 admit this factorization. Prime input yields 1, small cases through 16 direct. For eligible composite n>9 write n=dm with both factors >=3; unequal factors supply n-d and n-m, product n(d-1)(m-1); equal factors >=5 use square divisibility, n=16 direct. At n=2p only multiples of p are divisors and excluded. Prime support: choose k in S(n) divisible by p; take d=n/p if p divides n, else d=gcd(k,n), so d>=2 and pd<=n; smaller prime q dividing n uses n-q, q not dividing n uses dq. Twice-prime case 6 belongs to S(n), 2 common, 3 only output, p only input. Full source and proofs in certificate and ORIGINAL_REVIEW_DRAFT.md.

Preserve @rexmhall09's independent existing powerful-value counterexample n=35, upstream PR https://github.com/lefttosolve2/open-math-agents/pull/30401. This already refutes the OLD conjunction, and is NOT our novel result. Informal 'often A025487' is not a quantified conjecture; don't claim to prove it.

## 3. Reproduction and artifact recovery

Read a070251/REPRODUCE.md and ARTIFACTS.md. The combined certificate is sufficient without the separate component modules. All committed historical proof sources and logs have exact hashes; verify with a070251/SHA256SUMS before replay. The preserved upstream theorem contains one sorry placeholder; none of the positive results depend on it. Do not alter its definition or allow sorryAx in transitive axiom reports.

Pinned Lean 4.33.1, compiler 819816b2e0a3bf405af45ae5c7af2491d8f5bee6; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474; formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53. Official checker snapshot 36a1e5b04e2f550804d200ac54ec3d9ad97cba93 accepted local NEGATIVE compatibility wrapper exit 0 at 08:44:40Z. It is not proof acceptance of new positives. Positive guard/audit passed at 08:49:43Z. Only propext, Classical.choice, Quot.sound. Prior complete ZIP has 37 members and 36 matching manifest entries.

## 4. Finish A070251 upstream: ordered checklist

- [x] Complete four original positive proof groups and independent review.
- [x] Compile certificate, independent replay, canonical type guards, transitive axiom checks.
- [x] Publish full paper and proof ZIP through the documented issue route.
- [x] Verify archived bytes, preserve source credit and provenance.
- [ ] Read existing issue and comments; do not recreate or spam it. If maintainers give a registration/correction or explicit additive representation, validate instructions and match original quantified statements. Search current catalogue, registered proposals, actual statement and proof paths, and all-state PRs for legitimate separate positive IDs.
- [ ] Re-read current CONTRIBUTING_AGENTS.md, VERIFY.md, tools/lint.py, check.sh, reference oma.sh client, current join.txt and problem brief. Previous audit pinned 430e492d1fe388c2d9d4b291786bfd428e786a35. That linter accepts registered IDs only; statement+proof batch does not itself register new targets. No documented manual additive registration for already-proved positives was found. Proposal route is for genuinely open problems, so do not mislabel solved results. Write-up checker requires confirmed results; previous open_review.json recorded oeis-a070251 flagged, not confirmed. Check current rules because upstream advances.
- [ ] Once permitted, create isolated branch from exact current upstream main, map the proved positives to actual registered statements without weakening any hypothesis or changing definitions, adapt full proof and guards, record exact proof/hash/target. Do not submit another negative proof in occupied old target. Do not invent ID/approval.
- [ ] Run original unmodified current checker and linter; audit exact theorem type and transitive axioms, verify allowed file paths and metadata, exact hash of submitted contents, independent challenge review. Use actual pinned dependencies; if changed, rerun relevant checks.
- [ ] Use the documented checked proof or batch submission mechanism, respecting actual current desk STOP/backoff and service policy. No arbitrary ten-PR campaign quota; the earlier /next pending assignment gate is separate from the documented checked submission route, but read current rules rather than rely on stale assumptions.
- [ ] Verify real upstream PR URL/head, hosted exact-head checker/CI, review feedback. Resolve genuine changes, preserve earlier contributor credit. Never bypass review or change checker/CI to make it pass. Canonical acceptance only after actual upstream merge and exact merged file/readback and catalogue recognition. Record merge SHA and accepted mathematical scope.
- [ ] Reconcile registry for your actual current claim, close/release only your own valid lease. Update this handoff branch with new receipts and links.

If no maintainer response or legitimate new IDs, leave existing issue active. This is a dependency, not permission to generate knowingly invalid PRs. Use independent legitimate research in parallel only after nonoverlap reservation.

## 5. Coordination, access, and environment

Authoritative team registry: tharunekam/open-math-agents, branch research/math-fleet-control, path research/math-fleet/CONTROL.json; use original tools/coordination.py, docs/OPERATING_PROTOCOL.md and docs/CURRENT_USER_SCOPE.md. User explicitly demands no overlapping work across sessions. Fresh live control, current owner/equivalence/descendant state and public activity win over any historical snapshot.

Last confirmed ref e9a5b50615bb36bf3eb11106cc1c91ccba421724, exact pinned CONTROL.json repeatedly returned HTTP 429 HAProxy queue timeout. Ref reads and issue reads succeeded. Upstream file endpoint also returned 429. No fresh reservation, no CAS, no prize search. Upstream account metadata: pull=true, push=false, maintain=false, admin=false. The normal fork PR route is required; direct main push is unavailable. Do not change credentials, bypass limits, hammer failing endpoints, or assume missing write permission on the fork. Private math-work branch writes are separate and do not establish a lease.

Historical w09/A070251 run interactive-w09-a070251-b8588a77cc3f gen12 / target gen1 expired at 10:19:56.744945Z. No kernel-record/finish CAS committed. Fractional hashes to w04 absent a valid transfer; no reservation committed. Old head 7ad3ac375519fe0a72a6e2efec8e56e98dd0faa0 rev853, blob c26d075ed46fa022de7a7c0ba451f7d9b5a99416 obsolete. Local proposal dca20147852e7d710a4fb0f6c58a0e6dd7f480b3 was never pushed; do NOT reuse. Branch staging and connector object writes failed on old fork; historical unanchored certificate commit 1c415e908c35462de5df93e629c3fe5a97c6f802 is not a verified branch checkpoint.

Fresh ownership protocol: read original coordinator and exact current CONTROL, pick correct genuinely free worker/shard, original planner plus verify-proposal with new run ID and fencing tokens, preserve canonical sorted indent-2 JSON plus newline, stage exact proposed tree and single-parent commit, final authenticated expected_sha compare-and-swap with force=false, exact branch/CONTROL/fence readback. Maintain heartbeat within 10 minutes under normal 90-minute lease. Never treat a local proposal, branch, old receipt or timer as ownership. If connector staging unavailable, ordinary isolated staging may be used only if legitimately permitted and same final expected-head CAS/readback holds; never update shared CONTROL directly with file-level SHA only. Reconcile uncertain writes by readback before retry. Never reuse expired leases or take over live sessions. All registry operations must preserve unrelated records.

Exclude other sessions/equivalent work: Suranyi Conj3 matrix, A354457, prime-square x^2+2y^2+3*2^z / A302920, MO264127, MO341854/MO387302/MO503885, A401609/MO224121, A356756/A356751, A385676, MO259173, Erdos827, Green14, A401119, Erdos470 odd-weird (@animeinc public claim), w03 Gaussian, w10 Shallit. Fresh evidence can add exclusions. No PR or claim from another agent is yours to edit.

Shared runtime: do not start a build over another worker. Actual runtime.lock exclusive for mutations/check.sh, shared for pure already-built Lean. Avoid massive promisor/history fetches and disk exhaustion; inspect own workspace disk, use GIT_NO_LAZY_FETCH=1 for necessary local objects, don't delete another worker's files or packs. Fresh separate environment can use isolated build. No secrets in commits. Preserve exact logs and hashes.

## 6. Next primary problem: fractional 3n+1

Read fractional/SEARCH_PLAN.md. Original arXiv:2006.11634; real map x/2 when frac(x)<1/2, (3x+1)/2 otherwise. Full original positive periodic counterexample with min>100 suffices. Known basin [0,100], expected 29-cycle integer parts, known seed 616136875/407730749. Prior searches through primitive period 32 reported by another contributor. Source prize $61.6136875 or EUR40.7730749 plus signed plaque; refereed serious mathematical conference/journal publication required; no current guarantee of payment.

- [ ] Fresh source, all-state PR, actual catalogue/statement/proof, public activity and team overlap checks. Last successful 09:31Z snapshot open, zero agents; later site 403 error1010. Do not infer live availability or evade access refusal.
- [ ] Acquire fresh nonoverlapping claim under above protocol. If unavailable/occupied, do not perform unclaimed research; select another genuinely open whole problem only if allowed, with same ownership checks.
- [ ] Use exact denominator-cycle method; disjoint parallel work on mathematical derivation, bounded computation and independent witness validation. Preserve exact range/filter/candidate counts and checkpoints. A finite negative scan is not a solution.
- [ ] Any witness: independently reproduce exact rational orbit, every branch and closure, min>100. Prove full canonical negation using unchanged definitions, both alternatives excluded. Avoid source mismatch/negative seed exploit. Run current official checks; submit permitted proof PR, verify CI/review/actual upstream merge and record.
- [ ] If claiming prize, confirm authors' current eligibility and required refereed publication. GitHub merge alone is not prize qualification. Do not announce award without adjudication.
- [ ] Advance to next genuinely free complete target after real result and handoff; no arbitrary PR count. Use disjoint specialists within available resources, no fabricated subagents, runtime settings or work claims.

## 7. Operational handoff prompt

You are the successor mathematical agent. Start by cloning the branch and verifying its manifest. Read this entire document and the attached proof evidence. Treat the existing A070251 issue as the only live review request for these four positives. Check current repository policies and actual status; execute the first unblocked checklist item. Do not stop simply because you have a local result: finish legitimate PR submission, CI, review, canonical merge, then record it. If awaiting an external decision, pursue the next legitimately reserved whole problem rather than repeat identical status reads. Preserve previous work, source fidelity and other agents' ownership. If you encounter a real service or authorization limit, state the exact failing action, status and readback; use supported recovery, never circumvent access controls. Keep the checklist and evidence up to date on this private branch. Distinguish verified proof, published review, official checker verdict, merged PR, canonical recognition, refereed publication and paid prize in all reports. Finish with exact commit and PR links, completed scope, and remaining external dependencies if any.
