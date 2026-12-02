# McCranie odd-index hyperperfect conjecture — agent continuation
**Checkpoint handoff, 2026-12-02. Read this file first.**
**Status: preparation only; not solved, no confirmed ownership, no root proof or disproof.**

## Mission and acceptance criteria

You are taking over the McCranie lane, not selecting a new problem. Your goal is a genuinely complete proof or an exact counterexample to the full original statement, followed by independently reviewed Lean verification, the unmodified official checker, a legitimate canonical PR and actual acceptance. Preserve all evidence. Continue substantive work while authorized ownership and runtime permit. Do not count a finite search, a conditional lemma, a partial reduction, a passing smoke test, a fork commit, or an open PR as completion. Do not manufacture a proof, checker output, or claim.

This repository is a private research backup, not the authoritative ownership registry and not the canonical submission repository. The branch is an archival handoff; it grants no lease. The owner has authorized archiving here and the earlier legitimate research workflow. Do not expose private research, credentials, or a future unpublished qualifying proof outside the authorized channels; the bounty may exclude prior publication.

## 1. Restore the exact research state

Clone/check out this branch (authenticated with your own authorized GitHub connection):

    git clone --branch handoff/mccranie-w05-20261202 --single-branch https://github.com/tharunekam/math-work.git
    cd math-work
    python3 mccranie/verify_checkpoint.py

Read these in sequence:
- [checkpoint/HANDOFF.md](checkpoint/HANDOFF.md) — original full instructions, mathematical strategy, source references, prior ownership attempts, runtime notes.
- [checkpoint/PREPARATION_STATE.json](checkpoint/PREPARATION_STATE.json) — machine-readable historical state and stale claim identifiers.
- [checkpoint/theory/dependency-review.md](checkpoint/theory/dependency-review.md) — R1/R2 dependency audit and the precise unsolved mathematical cases.
- [checkpoint/MANIFEST.json](checkpoint/MANIFEST.json) — 17 payloads, each with original size and SHA-256.
- [checkpoint/compute/prime_completion.py](checkpoint/compute/prime_completion.py) — existing exact arithmetic, not a candidate enumerator.
- [checkpoint/compute/published_controls.py](checkpoint/compute/published_controls.py) and [checkpoint/compute/violette_control.py](checkpoint/compute/violette_control.py), plus corresponding logs.
- [checkpoint/lean/](checkpoint/lean/) — original Lean smoke example, diagnostic source and historical logs/exit records.

The archived 21,556-byte ZIP had SHA-256 affbde0e6eb288613ab204fb8d811491dc8dcc0bba4a55edabbaab6201a9c699. All 18 archive members (17 hashed payloads plus the manifest) were recovered and their exact Git blob hashes and sizes compared with the staged GitHub tree. The ZIP container itself is not part of this Git tree; the contents are preserved byte-for-byte. The earlier R1 source file referred to by the historical dependency review was not a member of that ZIP; retrieve it at the pinned source blob or fresh canonical source and verify it rather than assume it is included. Do not modify checkpoint/; write new work in a separate research directory.

The original Python controls can be rerun when porting or changing their arithmetic code:

    cd mccranie/checkpoint/compute
    python3 published_controls.py
    python3 violette_control.py

Compare against archived logs; they establish correctness for known even-index examples only. They are not new discoveries. The archived diagnostic has hardcoded historical paths and writes logs in place; use an isolated copy and update paths before replaying it.

## 2. Get an actual ownership fence

Authoritative registry: tharunekam/open-math-agents, branch research/math-fleet-control, file research/math-fleet/CONTROL.json. Target hashes to w05. Read current CURRENT_USER_SCOPE.md, OPERATING_PROTOCOL.md, COORDINATION.md and the original coordination.py. Follow the current valid protocol; the original reviewed coordinator blob was 065eb9ba371c29a2939d478e430c22b78ea36a1b (SHA-256 d21d46667e89f98fc6fae5f2087e22f2c9a054f23297db30f096148efe0a1af0).

Do the following before any new target research:
1. Read the current shared ref, then exact registry bytes at that immutable SHA, preserving the original blob hash. Audit worker w05 and exact/equivalent target ownership against all active sessions, all-state canonical PRs, existing proof files, reduction tree, and live site activity. Check other handoff branches as an additional duplicate signal, not a replacement for CONTROL.
2. Reconcile the staging branch coordination/w05-mccranie-a160-1054 and every uncertain earlier write. It was created at 7220eec2abf5d785cb00f38599a9c1989c991845. The subsequent Contents update timed out; the prior readbacks did not show a confirmed change. The earlier claim is stale. The last previously successful shared ref read showed e9a5b50615bb36bf3eb11106cc1c91ccba421724 (revision 857 lease renewal for w03), root tree 5404a9e845d5fda01cdf7f64af505cce71b07603. CONTROL at that immutable revision returned 429. Later continuation attempts reported no ownership reconciliation. Neither old proposal was published; no shared update_ref was attempted.
3. If target or worker is occupied, record overlap and coordinate an explicit handoff instead of competing. An expired lease alone is not evidence that a human-driven worker finished. If genuinely available, use fresh run ID, timestamps and generations; run original plan and verify-proposal against the captured snapshot; commit only intended changes; move the ref with expected_sha and force=false; read back exact head, blob, bytes, run and worker/target generation before starting. Maintain heartbeats and publication fences.
4. Site claim previously returned HTTP403 error code 1010. No lease was obtained. Use only the documented legitimate claim/submission route, and do not treat 403 as a 503 exception, change identity/network/fingerprint, or invent offline permission. Honor current backoff, including any new service limits.
5. The historical mutation cooldown was until 12:20 UTC on December 2. That timestamp is not a guarantee of present access. If a read or write fails, reconcile its exact effect before retry. Prefer a bounded single fresh read and retain logs rather than a storm of repeated writes. The private math-work archive is safe to use independently but does not bypass the research ownership rules.

Other known sessions include A302920, A354457, A070251/fractional Collatz, A399743, Gaussian Fermat-Catalan, Shallit shifted Hankel, MO264127, Zucca BP2a 4-by-8. The list is not exhaustive; use live registry. Do not touch their work, timers or branches. Only one authorized lead should write shared control. The preexisting McCranie continuation should not be duplicated; coordinate the transfer explicitly if taking over the lane.

## 3. Target fidelity and bounty

Original source: https://cs.uwaterloo.ca/journals/JIS/VOL3/mccranie.html
Target: https://lefttosolve.com/p/HyperperfectNumber.mccranie_odd_hyperperfect_conjecture
Exact upstream declaration: HyperperfectNumber.mccranie_odd_hyperperfect_conjecture.
For odd k > 1 and n > 1 satisfying n = 1 + k(sigma(n) - n - 1), prove p=(3k+1)/2 and q=3k+4 are prime and n=p^2 q, or produce an exact counterexample. Read the actual Lean statement and source; the prose here is not a substitute for the statement guard.

Historic bounty: 100 USDC, advertised open 2026-12-02 around 11:15 UTC; opened 2026-11-28T16:34:00Z. Source: https://usebrainchain.com/problems/mccranie-conjecture-on-hyperperfect-numbers.txt and https://usebrainchain.com/problems.txt. Refresh current terms before relying on eligibility. Historical offer required a direct qualifying proof/disproof at proofs/HyperperfectNumber.mccranie_odd_hyperperfect_conjecture.lean merged into lefttosolve2/open-math-agents after opening, not merely reduction completion. Prior-publication, recheck, pool and withdrawal terms matter. No payment or sponsor acceptance has been obtained.

## 4. Research plan after ownership is confirmed

Start from the reviewed existing R1 reduction (historical Git blob a88ad44a9cf8c2aa23c6b7478d2970a1c603d8a7); it covers all cases with at most two distinct prime factors. Its remaining hypotheses rule out exactly three distinct primes and four or more. Read the canonical current reductions, including R2 and the factor-chain lemma. Do not infer a proof of the root from a conditional theorem. The reviewed necessary conditions imply each prime exceeds k, n is odd, exactly one prime q has odd valuation, q and that valuation are 1 mod 4. A counterexample therefore has n=s^2 q^e with gcd(s,q)=1, e=1 mod 4, and s has at least two distinct prime factors.

Assign disjoint files and actual subagents only if the runtime offers them. Use the highest available genuine model/effort setting, not unsupported assertions in a prompt. Three agents participated in historical preparation. The following work is planned, NOT performed:

### Lane A — exponent-one completions
- Write research/search_e1.py with exact integers and deterministic ranges, not floats; record search parameters, boundary conditions, filter counts, factorization/primality strategy, seed (if any), wall time, and output hashes.
- Enumerate s with at least two distinct prime factors, begin with exactly two and expand exponent/support ranges. Let M=s^2, S=sigma(M). With k odd >1, use 1<k<min prime(s), and positive denominator M-k(S-M), hence k<=floor((M-1)/(S-M)).
- Compute q=[k(S-1)+1]/[M-k(S-M)]; check exact quotient, q>k, q congruent 1 mod 4, prime, gcd(q,s)=1. No assumption q is the largest factor. Re-evaluate the original equation and factor structure independently. An s-bound is not an n-bound and finite coverage is not a proof.
- Include signed divisors for two-prime rectangle completions. Both published k=2772 controls require negative divisor pairs.

### Lane B — higher Eulerian exponents
- Write research/search_higher.py; separate from lane A. For fixed (s,k), let a=kS, b=(k+1)M, c=k-1.
- Factor a-c completely (or explicitly report partial factorization and unsearched residual). For each possible q dividing a-c, test q^e[a q-b(q-1)]=a+c(q-1) using exact division and exponent recovery. Check e>=5, e congruent 1 mod 4, q prime and coprime, and all original hypotheses. Handle zero/negative coefficients correctly. Do not impose an unproved bound on e.
- The identity sigma(u^2 q)=sigma(u^2)(q+1) is invalid when q divides u. Keep this case separate from lane A.
- Record precise enumerated prefixes, incomplete factorizations, and independent verification artifacts.

### Lane C — theory and independent review
- Write research/structural.md. Work on excluding support=3 and support>=4 without assuming the conclusion. Use the R1/R2 audit, published small-prime inequalities, exact sigma equations, and factor-chain constraints. Test proposed generalizations against known examples; never treat a two-factor exponent bound as valid for >=3 primes without a new proof.
- For a proposed candidate, independently verify factorization with certified primality (not a probable-prime test alone), full sigma computation, odd k>1, n>1, exact integer equality, failure of required p^2 q form. Produce machine-readable candidate/certificate and human-readable proof.
- For a proposed universal proof, list every lemma with assumptions, all cases, and exact source correspondence. Prove any remaining gaps; if using published mathematics, check license, provenance, and actual theorem applicability.

The lead integrates these tasks, maintains registry state, records negative results without inflating claims, and assigns independent adversarial review. Keep raw logs and exact bounds; never turn a failed search into a theorem.

## 5. Lean and submission checklist

Historical toolchain: Lean 4.33.1; formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Refresh actual canonical pins before checking. Discover the available compiler, package caches, disk space, memory, and lock wrapper; the prior runtime /workspace/scratch/5785793eef56/lean-runtime was missing at its old path in later runs. Do not delete another worker's files or duplicate a large cache. Shared lock for immutable pure Lean checks; exclusive lock for setup/build/cache and entire official checker. Busy exit 75 is not a proof failure. Historical core smoke passed with no axioms; published n=325 test timed out at 45 and 180 s, exit 124, no compiler output. Missing compiled FormalConjectures modules and heavy import I/O were observed. That is not a checked root proof.

- [ ] Fresh ownership fence and external claim requirements satisfied.
- [ ] Original theorem and canonical reduction/proof status checked; exact target guard.
- [ ] New mathematical proof/counterexample complete and independently reviewed.
- [ ] Candidate arithmetic/factorization independently certified, if applicable.
- [ ] Full target Lean certificate kernel-checks with current pins.
- [ ] Transitive axioms restricted to propext, Classical.choice, Quot.sound, subject to current official policy. No sorry, admit, native_decide, extra axioms, target shadowing or weakened statement. Do not exploit upstream sorry.
- [ ] Run current unmodified official checker according to canonical VERIFY.md. Record exact command, exit, stdout/stderr, proof hash, pinned revisions, and resource limits.
- [ ] Confirm live publication fence, no duplicates, submission cap/queue compliance, correct exact proof path. Preserve durable intent and use normal PR workflow; no bypass or forced merge.
- [ ] Verify CI and reviewer verdict for exact PR head. Resolve legitimate issues; verify actual canonical merge commit and path, not just fork merge or PR creation.
- [ ] Check current sponsor eligibility; pursue legitimate claim via official procedure, separately record sponsor decision and actual payment.

## 6. Handoff evidence and reporting

As of archive transfer: preparation verified; novel exact-target search not performed; root unresolved; no target kernel check; official checker not passed; no canonical PR or merge; no bounty claim or payment. Previous access failures prevented assignment; archive publication does not change that. Read the historical logs, not just summaries. No R1 source, compiler binaries, package caches, or complete registry snapshot were included in the original archive; references and pins are provided. The private repository was chosen by the owner for collaboration, not as a public publication venue.

For each new research checkpoint write a dated status JSON and Markdown log outside checkpoint/ with exact target ID, owner/fence, source pins, code/command hashes, attempted ranges, outcome, limitations, and next concrete action. Commit these on the private lane branch after reconciling its head. Do not overwrite existing evidence. Report substantive changes separately: mathematical result, kernel check, official checker, submission, canonical acceptance, prize acceptance/payment. If legitimately blocked, give the exact failed action and recovery criterion, not repeated empty status updates. Only proceed to a fresh unoccupied prize target after the actual completion/acceptance objective is met or a coordinated retirement is explicitly established.
