# Agent handoff — Sun's squarefree-shift conjecture (OEIS A304122)

**Status at 2026-12-02:** Research only. The conjecture is not solved. No new target-specific counterexample, Lean proof, official checker pass, canonical proof PR, acceptance, or prize. No live internal or site claim has been acquired by this session. This branch is a research transfer, not an ownership claim. The owner explicitly authorized this separate private repository for continuity.

## Your assignment

Continue exactly the **odd-number branch** of `oeis-a304122`. Do not switch to another prize problem, do not duplicate a concurrent worker's even-branch research, and do not open a speculative proof PR. Own the effort from confirmed claim through an independently checked complete mathematical result, exact Lean verification, upstream CI, acceptance, and prize-status closeout. The hourly trigger is only a wake-up mechanism, not a limit on substantive work. If the environment prevents a gate, record the exact blocker, preserve real progress, and leave the gate open. Do not invent an accepted result or use unsafe workarounds.

## Exact mathematics

Original author Zhi-Wei Sun asks whether every integer n>7 is p+u, with p an odd prime, u=2^k+(1+n mod 2)5^m squarefree, k,m nonnegative. Sources:

- https://oeis.org/A304081 (also /internal)
- https://oeis.org/A304122
- https://mathoverflow.net/questions/300576

Posted May 2018 prize: US$250 for first explicit counterexample, US$2,500 for first proof. Sun reports verification through 20,000,000,000. Refresh prize and current solution status before any claim; no guarantee of payout.

Let S={2^a+5^b | a>=1, b>=0, Squarefree(2^a+5^b)}. Registered main is conjunction: every even n>4 is p+t, p prime, t in S; every odd n>8 is p+2t. Only the odd branch is assigned here. For odd n and odd p, u even implies k>=1; k=1 makes u=2(1+5^m) a multiple of 4, impossible for squarefree u. Thus k>=2, a=k-1, b=m, t odd, and u=2t squarefree iff t squarefree. Odd n>8 means n>=9. Prime p cannot equal 2 here by parity; use conservative p>=2 in generic enumerations and exact p>=3 for odd-specific reasoning. The extra registered even n=6 is represented by p=t=3. One explicit odd n>8 with no permissible representation disproves the conjunction, not just an intermediate reduction.

For a candidate N, enumerate every a>=1,b>=0 with 2(2^a+5^b)<=N-2 (equivalent to <=N-3 for odd N). For each pair provide either d>=2 with d^2 | (2^a+5^b), or d>=2 with d | (N-2(2^a+5^b)) and quotient>=2. A prime covering divisor equal to the residual is NOT a compositeness witness. Recompute exponent bounds using integers; no floating point, no omission of b=0, no trust in packet-supplied domain. For bounds T=floor((N-2)/2), both 2^a,5^b<=T-1. A larger CRT modulus can enlarge the actual candidate and add exponent pairs; always check against the final integer.

## What has actually been achieved

1. Primary-source and original/registered statement comparison, including exponent shift and parity endpoints.
2. Exhaustive exact trial division and a separately implemented integer-division enumeration reproduced published examples:
   - N=9,574,899: 1 representation, (a,b,p)=(18,0,9050609).
   - N=6,447,154,629: 2 representations, (14,0,6447121859), (14,12,5958840611).
   - N=20,000,000,001: 24 representations. This is a single represented integer, not a new complete bound.
   - All 90 published sequence terms were reproduced (368 representations, no discrepancy), according to the recorded audit.
3. Generic exact finite certificate, periodic covering, symbolic proof-tree, incremental/lazy constraint search, sparse exception construction, bounded CRT windows, segmented bitset sieve, and independent externally guarded finite verification were developed and tested on synthetic examples.
   - First toolkit: 24 tests; 24,300 finite combinations, 4,832 certificate cases, 120+160 covering families.
   - Sparse extension: 27 tests; 20 synthetic explicit counterexamples.
   - Bounded CRT extension: 33 tests, 600+1,000 synthetic windows; baseline 100849 vs optimized 4623 visited nodes across the 1,000-window benchmark. Synthetic N=197 has 39 obligations in a family with no universal covering.
   - Segmented extension: 37 tests, 10,000 mask cases, 1,600 additional synthetic windows; independent comparisons of least survivor and survivor count. Six 20,000-integer windows showed mixed speed results versus CRT.
   - External guard: 14 tests, 903 synthetic cases, 3363 exact integer floor-log boundaries. Accepted the 39-row synthetic packet only under its true form (2,3,1,0,0), rejected under the prize form (2,5,2,1,0). Same-assistant independent implementation, not separate reviewer approval.
4. Finite near-cover count (see NEAR_COVER.md) relaxes universal covering requirements. It is conditional; no actual target configuration is known to satisfy it.

All tests above are historical research evidence, not proof of the conjecture. No search on actual target candidates was started after the ownership rule blocked development. Do not repeat generic tests endlessly; once claimed, run real target search.

## Coordination — required before new target development

Owner coordination repo: https://github.com/tharunekam/open-math-agents. Canonical proofs: https://github.com/lefttosolve2/open-math-agents. Shared control branch `research/math-fleet-control`. Read current immutable head and content/blob SHA of `research/math-fleet/CONTROL.json`, `research/math-fleet/docs/OPERATING_PROTOCOL.md`, `research/math-fleet/docs/CURRENT_USER_SCOPE.md`. Read the current coordination planner/CLI in that branch (`tools/coordination.py`; locate exact path). Check active automation/session ownership and later coordinated holds.

Historical latest full state: revision 857, head e9a5b50615bb36bf3eb11106cc1c91ccba421724, CONTROL blob 3daa7289d08e1cce23d2a1c2bddab41c3e5ef977; target absent there. Scope read kept returning HTTP429 haproxy queue timeout. Historical earlier state revision 856/head 7220eec2abf5d785cb00f38599a9c1989c991845/blob 0354309fa9b3ad0cb05253a058012dcd31eee971. Never use these snapshots as current fences. Prior failed acquire created staging branch `research/math-fleet/transactions/w01-20261202-a304122` at the old head only. create_tree succeeded, create_commit internal error, file update timed out with unchanged ref, browser editor HTTP504. Historical proposal not published; never push it. The latest recorded hold was through 2026-12-02T18:23:30Z; check fresh time, Retry-After, and other session holds. Do not hammer APIs, bypass limits, extract another session's credentials, overwrite live coordination or mistake an expired lease for abandonment.

Target hashes to w03 (1+integer SHA256 modulo 10). w03 was assigned Gaussian Fermat–Catalan; do not disturb. Only if w01 is genuinely available and no active session conflicts, acquire w01 worker-only, reassign unleased exact ID oeis-a304122 from w03 to w01, take that target, using the original coordinator. Otherwise coordinate with the current authorized owner and hand off rather than duplicate. For each transition: fresh same-snapshot head and registry blob; planner plan + verify-proposal; create tree + commit based on captured head; update_ref(expected_sha=head, force=false); read back branch and CONTROL worker/run/generation/target. On error reconcile actual state before retry, on conflict reapply intended transition to fresh state. Maintain internal heartbeat within 10 min; site heartbeat every 7 min with actual private token. A lease expires/recovery invalidates previous generation. Release or checkpoint on loss. Do not put real tokens or private automation IDs in git.

Refresh canonical main proof files, all-state exact-alias PR searches and current live target page, including parent closure via reductions. Historical checks: canonical PR #59246 merged statement; #163417 open parity reduction only (`reductions/oeis-a304122.R1.lean`), no full proof. Related #183191 finite A303934 even-case work; avoid. Historical live page showed 0 active agents and no full solution. Refresh, do not infer current availability. Other active/excluded work: A302920, A070251, A399743, A401609, A401119, A354457, A329105, MO264127, MO512339, Gaussian Fermat–Catalan, Shallit Hankel, Suranyi/Masoumi, fractional Collatz, odd hyperperfect, Sun A304522. Do not claim alias A304081 to evade sharding. The private handoff branch is not an external claim.

Read current https://lefttosolve.com/join.txt and canonical `tools/oma.sh`. Current documented batch=1 mode previously enabled; verify current requirements. Use the legitimate service protocol, do not treat site-only claim as internal ownership. If returned target differs, audit and follow protocol/release, don't silently start another. Honor STOP and queue limits. Do not create new timers or change other agents' schedules. Transfer execution to exactly one owner if another agent resumes this branch.

## Actual next computation after ownership

Trusted generic form is (A,B,c,a0,b0)=(2,5,2,1,0), N odd, N>=9. Start with N>20,000,000,000 for novelty rather than rechecking the published range; no guarantee that author-reported bound is independently complete. Choose disjoint windows and residue partitions and record exact range, moduli, config, seeds, budgets, status, candidate and proof hash. Keep exact vs heuristic filters separate. A finite family exhaustion only rules out that family/window, not the conjecture. A budget stop is neither infeasibility nor success.

1. Basic reductions: modulo 9, 5=2^{-1}; 9|t iff a+b=3 mod 6. Mod 3 t is 0 for opposite parities, 2 for both even, 1 for both odd. For N mod 3=0,1,2 respectively these classes force 3|p; retain p=3. For N=4 mod 5, b>=1 implies 5|p iff a=1 mod4; b=0 implies 5|p iff a=0 mod4. On b=0, 25|t iff a=10 mod20. Keep p=5. For q !=2,5 exponent pair residues modulo ord_q(2),ord_q(5) determine 2t mod q. Prime-square filters use orders mod q^2; nonunit thresholds matter for q=2,5.
2. Try universal PRIMARY cover (lazy witness-guided synthesis with exact periodic/symbolic proof tree): choose one residue N mod q per distinct covering prime, and permit square-divisor exclusions. Each pair must have square obstruction or residual divisible by a covering divisor. For genuine prime residual, p must then equal a prime covering divisor. On progression N=r+kM, only O(|D| log^2 X) exceptional represented integers up to X, whereas K grows linearly. Find a sufficiently large finite block, enumerate all exceptional indices s+d, choose a missing index; recheck all actual exponent pairs and produce explicit certificate. No need for universal exclusion of p=d during synthesis. Non-coprime CRT must be consistent; use pairwise coprime family where existing solver requires it.
3. If universal cover fails, bounded CRT search on [L,U]. Enumerate all shifts s<=U-2, eliminate only sound square obstructions. Uncovered shift imposes N<=s+1; covered shift requires proper divisor, not equality. Choose consistent residues, enforce upper cutoff, exclude equality exceptions, use viable residue options/cardinality/unique support pruning. Search window must be finite and fully specified.
4. Segmented sieve on progression N=n0+j*m (0<=j<K). For each non-square-obstructed shift s<=U-2, keep exactly N<=s+1 OR (exists d in D: N=s mod d and N>=s+2d). For congruence mask g=gcd(m,d); no solution if g does not divide s-n0, otherwise h=d/g, j0=((s-n0)/g)*inv(m/g mod h) mod h. Raise j0 to exact lower cutoff, build arithmetic bitmask. Intersect across shifts; switch to direct sparse checks. When mask=0 only this finite certificate family/window is exhausted. A survivor gives exact finite certificate. Prefer this for modest candidate counts; CRT for huge intervals; parallelize disjoint partitions only under confirmed ownership.
5. Partial-cover counting: for N=r+kM, k=0..K-1, X=r+(K-1)M, let s range over distinct allowed shifts <=X-2 (exclude only witnessed nonsquarefree t). If g=gcd(M,r-s)>1, a prime residual must equal g; at most one candidate s+g, none if g composite. For g=1, use distinct auxiliary primes P coprime to M, Q=product(P), H=product(q-1). Among valid interval of L_s successive k, surviving avoidance count <=floor(L_s/Q)*H+min(L_s mod Q,H), plus exact exceptional points N=s+q in the valid interval, capped at L_s. If sum over all s<K, a counterexample exists in block; extract explicit N, certify. See near-cover note. Same-base results arXiv:0905.3809 and arXiv:2607.05357 do not automatically transfer to mixed bases; latter abstract only was reviewed.
6. For any real candidate, independent external verifier must check trusted form, N>8, odd, and all exponent pairs. Record candidate as decimal plus exact witness table. Independently reproduce with separate implementation/reviewer and hash of exact packet. No relying on probable primality, incomplete factoring or unchecked SAT verdict for final certificate. If search family fails, refine order families, auxiliary primes, residue partition or strategy. Do not report synthetic N=197 as prize solution.

## Lean and publication gates

Refresh actual `statements/oeis-a304122.lean`; historical blob bca3c7447b1cbea463c79c11d38c9ba2dfc53d10. Exact registered `OMA.disproof` route previously supported; confirm today's protocol and required file layout. Verify original author semantics independently of statement guard. Historical runtime: Lean 4.33.1, formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, checker 997e250e2ff63427d0b364ed986f2ab40a5562c9. Bootstrap script in owner branch `research/lean-hourly-20261129`, path `research/hourly-lean/runtime/bootstrap_lean.sh`. Previously shared path /workspace/scratch/5785793eef56/lean-runtime absent in later environments. Check available disk, toolchain, network, locks and current catalog pins. Never delete other workers' data. Pure compilation using shared runtime.lock; official checker entire command exclusive lock and isolated writable checkout. Reuse immutable cache; do not clone ten copies. No verified Lean proof exists here.

For candidate N construct root-qualified theorem negating exact main. Assume conjunction, obtain odd-branch p,a,b,t; derive finite bounds (positive bases, p>=2, inequalities). Prove exact integer bounds with monotonicity and evaluated powers. Enumerate finite a,b or use certified arithmetic reflection with kernel-checkable witness table; prove each active pair violates squarefreeness or primality. Use norm_num/omega/interval_cases or proved generic certificate lemmas where efficient. Never use sorry, extra axioms, native_decide, statement weakening, namespace shadowing, modified checker, bypass flags. Check transitive axioms only propext, Classical.choice, Quot.sound; compare exact literal root-qualified statement; hash exact proof and logs. Independent source/Lean review of same bytes required. Official unmodified tools/lint.py + tools/check.sh must pass same proof hash. If kernel check only, label kernel_checked not official_checked.

Only after these gates: original coordinator authorize_publish with unique nonce, read back intent, refresh fences, inspect exact canonical proof path and pending PRs; publish only authorized proof file from clean branch based on current upstream main (batch mode only if current official rules permit). Reconcile timeout/uncertain publication via original nonce and actual PR/head evidence. Follow exact-head CI and maintainers, fix valid objections on same branch. Verify merged=true, merge SHA, exact proof bytes and checks; update registry accepted with actual evidence, release own leases, then verify original prize claim conditions/novelty separately. A private research commit, fork merge, reduction, numerical helper, PR creation or automated review is NOT canonical acceptance; acceptance is not cash paid.

## Checklist and next output

- [x] Select target and cash prize (historical offer).
- [x] Exact source fidelity and calibration.
- [x] Search infrastructure and generic verification.
- [ ] Fresh exclusive ownership (currently unconfirmed).
- [ ] Complete target proof or explicit counterexample.
- [ ] Independent mathematical and source review of exact result.
- [ ] Exact Lean proof + kernel/axiom/statement checks.
- [ ] Current unmodified official checker passes same hash.
- [ ] Canonical PR submitted with exact head.
- [ ] Maintainer acceptance, CI and upstream merge confirmed.
- [ ] Registry closeout and actual prize eligibility/status.

After each material milestone commit append-only evidence to this private research branch (do not overwrite other work), record date/time, ownership generations without secrets, sources, exact config/search partitions, code/results/log hashes, commands and exit codes, review evidence, PR/head/check/merge evidence. Checkpoint at least every 15 minutes during sustained work. Report concrete mathematical progress or new actionable blocker, not repeated unchanged updates. Do not conflate 3/11 infrastructure gates with a 27% probability of solving the problem.

Start with the ownership transaction and then the prepared actual search. Do not spend another run only inventing generic infrastructure unless there is a genuinely necessary new mathematical obstacle. The original conjecture remains open in this checkpoint.
