# Research continuation — root 642b65f9 — 2026-12-02

**Read this before modifying any proof or making an upstream submission.** This is a research checkpoint in the user's private math-work repository, not a claim of solving or receiving payment for an open problem. Preserve the existing main branch and other agents' branches. Prioritize finishing A350417 (closest to a complete formal result), and independently pursue the Pell prize problem. A399743 is a general-theorem research lane, not a cash prize. The user's goal is a complete, source-faithful solution through real upstream acceptance, not a quota of PRs.

## Start here on a new device

Clone the user's private repository branch, then change into this checkpoint:

```sh
git clone --branch handoff/root642b-research-20261202 --single-branch https://github.com/tharunekam/math-work.git
cd math-work/checkpoints/root642b-20261202
python3 restore_checkpoint.py
```

The repository contains every byte of the **23 recovered originals** (6,314,605 bytes total), stored as one lossless ZIP bundle and four ordered Pell ZIP chunks, plus the independently retained integrated packing ZIP. It also includes **183 original searchable source/evidence files** under `sources/` (verified exact Git blob identities against the recovered transfer), and twelve directly accessible standalone certificates/logs/proposal files from the preceding commit. The restore script reconstructs all 23 original files into `restored/archives/` and verifies every SHA-256, checks the searchable source mirror fingerprint and validates archive readability. See [ARCHIVE_INVENTORY.md](ARCHIVE_INVENTORY.md) and [RESTORE.md](RESTORE.md). No ChatGPT Library, original session filesystem, or other device's cache is needed to recover these archived bytes. Use the original archives, not partial mirrors, to build. Existing dependencies must be installed at their pinned versions. Transient, never-saved worktree files (including any later unarchived stock-refinement development) and the Lean runtime/cache are not included; recover or regenerate them rather than inventing evidence.

## 0. Current status and exact scope

| Lane | Verified work | Outstanding |
|---|---|---|
| A350417 square packing | All 61 lower constructions; real-to-grid and event-trace reductions; calendar soundness; 79 horizontal rejections; exact source maxima through width 33. Five separate numerical checks for widths 34–38 also passed. | Integrate the latter five via the stock-sensitive refinement, finish all upper checks 39–61, assemble unconditional theorem, correct the registered statement, official checker and canonical acceptance. |
| A399743 Fibonacci/Pascal | 51-term signed row-147 witness independently verified in exact arithmetic and Lean; earlier exact search excluded costs <=35 (not Lean formalized). | General proof for every n or actual counterexample at another row. No more row-147 counterexample searching. |
| A154536 Sun Pell prize | Sound generic Lean counterexample checker, known positive/negative controls, independent period-cover and search audit. | No target counterexample or affirmative proof; rethink search, register proper proposal, prove result, satisfy actual prize conditions. |
| MO264127.R1.H1 | Earlier contributor's nine degree-six/seven comparisons verified and merged in user's fork PR #139. Canonical PR #110919 reported merged by i-kacba. | Official status API receipt confirms canonical H1 acceptance credited to i-kacba; exact canonical proof bytes/raw CI still unavailable in the saved audit. H2 and original graph theorem not solved. Do not duplicate H1. |

No full original problem in these lanes is claimed canonically solved by this checkpoint. The saved official status record confirms only H1 (an intermediate step) was canonically accepted, by another contributor. No prize earned. The earlier 52-term Fibonacci witness and cost-51 UNKNOWN runs are superseded for n=147. The user specifically requests no arbitrary 10-PR stopping goal, but actual service throttles, ownership and maintainer decisions must be respected.

## 1. Reproduce first, then work

The exact frozen A350417 integrated archive is committed in `archives/A350417-integrated-proof-642b-v2.zip`. SHA-256 e5f7217decd98e7486016c20872f8b005698b5db4e9a8b1f73ba943d6416c914; 105359 bytes; Git blob 61fe7576b1b8bbeb70b575e4e37e2c06d957a322. All 54 manifest-listed payloads were rehashed on transfer. Unzip into a clean working directory and run `sha256sum -c MANIFEST.sha256`. Read its README and STATUS.json. Do not build on the archive's timestamps as if they were live ownership.

Pinned toolchain:
- Lean 4.33.1, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6.
- Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
- Formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53.
- Prior canonical protocol audited at 31fd65e096660d6da81424af5542cbe783d52500; fetch live version before publication.

With the pinned toolchain and cached package build paths, run `python3 build.py --lean /absolute/path/to/lean --dep-path <colon-separated-package-build-dirs>` inside the extracted packing archive. Use a clean new build directory. Serialize expensive builds on the same actual runtime lock; do not modify other sessions' caches. Previous MiddleChecks compilation peaked ~2.34 GB. New workspace may not contain old /tmp or /workspace paths. The snapshot includes historical kernel logs; replay exact sources before treating current installation as checked. No sorry, sorryAx, native_decide/nativeEqTrue, assumed target axioms, skipped cases or modified checker. Allowed axioms only propext, Classical.choice, Quot.sound.

## 2. A350417 — next primary target

Source https://oeis.org/A350417. Distinct integer side-length squares 1..n in a width-n strip, no voids/overhangs, maximize completely covered integer rows. Formalize the actual geometric model and all 61 published candidate maxima, not the tautological first-five lookup statement presently flagged at https://github.com/lefttosolve2/open-math-agents/issues/170089. Existing PRs 96694, 169249, 169457 are historical; inspect them and the critique before a new submission. Preserve credit to Beaulieu (2021), von Brömssen (2022), Schoenfield (2021) for prior computations/algorithms. This is a new formal verification of listed values, not first discovery.

### Frozen proof dependency graph (in archive, exact hashes in STATUS.json)

1. A350417ToGrid: normalize the full-width square at the bottom; integer-grid sampling with ceil origins preserves coverage and disjointness for integral side lengths; row conservation and event equations.
2. A350417LowerShared: explicit attainable constructions for all 61 widths, using shared source geometry.
3. A350417EventTrace: every legal GridPacking gives a complete EventRun and exact Realizes relation.
4. A350417Layout: 79 terminal traces are horizontally impossible, using 22 templates, 722 binary orientation splits / 744 leaves. Terminal membership/rejections verified, with independent Python orientation and template replay in archive.
5. A350417Vertical: reference search enumerates all partitions; earliest release and fuel-exhaustion soundness, verifyRuns_sound.
6. A350417Assembly: reduces source theorem to successful reference numerical checks.
7. A350417PackedEngine, MaskRefine, PackedCalendar, Atlas: exact calendar/mask and generic packed checker soundness. Base64 calendar has no carries under proven width bounds; exact first-release detection and truncation.
8. A350417SmallChecks: actual checked reference widths 1..20.
9. A350417NumericAssembly: encoded approval lists to semantic traces and source bound.
10. A350417ApprovedData: all literal encoded approval lists equal semantic approved data. No hand-picked incomplete list.
11. A350417MiddleChecks: actual packed checks 21..33, only propext.
12. A350417FinalAssembly: unconditional sourceMaxima_through_33; all_source_maxima_of_final_remaining still requires FinalRemainingPackedChecks (34..61).

A separate archived 34–38 stock-sensitive numerical checker run verified five exact Bool statements (3,7,1,0,0 terminal traces respectively; kernel axioms propext only). Widths 34,35,36,37,38 have published heights 83,96,95,108,99, and first-exceeding residual heights 50,62,60,72,62. This is not yet an integrated source theorem. See restored/archives/A350417-widths-34-38-kernel-certificates.zip and sources/packing/high-34-38/ for exact component source, inputs and receipts. The latest historical development included a proved A350417AvailFill.lean stock-sensitive partition completeness (SHA256 2b08419c7a93f2247ac421007ca0bdb059aba32b7f625aac54024c0d1009ac62), but that exact file is not present in the frozen integrated v2 archive. Retrieve a later verified copy if available or re-prove with exact interface. Do not imply its source was transferred unless manifest confirms it.

### Remaining work: execute in this order

- Recover latest stock-sensitive implementation/refinement source; check exact `Avail.check` inputs against ApprovedData. Prove equivalence or sufficient soundness for every legal EventRun, not just agreement with C++.
- Integrate 34..38 certificates via the checked stock refinement and produce an unconditional through-38 theorem.
- Complete numeric widths 39..61. Direct width39 reached memory guard; no proof. Reuse available-mask partition pruning and split the search on first partitions or deeper binary partitions with a checked exhaustive split lemma. Independent previous C++ reference found 3,923,074 event states and 79 terminal relaxed schedules, with 718,729 states at n61, 113,997 first partitions and 364 partitions above 1000 later events; worst n61 initial {30,31} was 128,094 states/1,621,630 candidate tests. This is useful benchmarking, not kernel certification.
- Check every branch, including empty/no-fill, insufficient stock, fuel exhaustion, earliest event, target boundary and out-of-range sizes. If a certificate is pruned, prove why every legal packing is covered. Split into disjoint work units, not duplicate brute force.
- Benchmark worst leaves before expanding. Avoid one enormous dynamically enumerated partition list; stock-sensitive generation is better than full dynamic generation. Old literal count benchmark n34 2,833 events / 46.62s / 1.38 GiB and naive extrapolation infeasible; pure-Init literalized n34 ~10s / 916644 KiB. Don't run unchanged huge searches. No memory/time limit exit counts as proof.
- After all 61 checks, compose unconditional real-coordinate maxima theorem and audit exact source hash/axioms. Re-run independent geometry and trace verification.
- Obtain source-correction review in existing critique #170089, not a new duplicate issue or another table-equality proof. Confirm current protocol: a reduction hierarchy may be appropriate for genuinely exhaustive cases. Historical constraints: 2–4 H definitions/lemmas per reduction, no unauthorized helper structures, parent definitions legitimate, leaf imports parent+Mathlib not sibling proof, file <=512 KiB, leaf 1800s, prerequisite 1200s. Stage depths only after parent accepted. Recheck rather than assuming these limits remain unchanged. Convert research native/public module syntax to canonical format without changing statement/axioms. No weakening or partial result claimed as full.
- Official unmodified checker, independent source fidelity, exact head/bytes and CI; merge only as allowed. Every required leaf and actual root canonical closure must be observed.

Historical C++ search and positive geometry files are preserved in earlier A350417 verified-research packet (see inventory). Reuse known 79 trace data and exact lower layouts from integrated archive. Do not repeat prior computation just to increase counts.

## 3. A399743 — positive row result, general problem

Source https://oeis.org/A399743. For each n, represent F_n as sum of distinct positive minus distinct negative entries in Pascal row n with disjoint positions, at most ceil(n/3)+2 terms. Check exact registered statement at canonical root and reduction https://github.com/lefttosolve2/open-math-agents/pull/36770. Credit Dresden–Li arXiv:2210.04322 / JIS 26 (2023) 23.8.7 and contributor connoranderson for period-five identity and folding/fast choose.

n=147 meets the 51-term budget:
- Positive positions (26): 1,5,6,7,8,15,18,21,24,25,32,33,37,43,49,60,66,69,71,78,104,110,139,140,142,146.
- Negative positions (25): 0,10,17,22,23,26,34,36,39,46,47,52,56,61,62,63,64,65,67,68,80,100,101,108,130.
- Positive sum 35059170956441993663441298144359441727731179, negative sum 35059170956439640250623056891686489130239081, difference 2353412818241252672952597492098.
- Folded base-5 code 2692253567216499348620001131633761123897964468732821; coefficient k = floor(code/5^k) mod 5 minus 2.
- True minimum lies in 36..51 from exact GMP lower search at budget 35 and this Lean-verified upper witness. The lower bound is computational research, not Lean certified.

Discovery: fold symmetry into 74 coefficients [-2,2], exact modulo 690899083 and 33274 join gives 105560 partial assignments of 25 coordinates; remaining 49 coordinates have a 48-dim integer kernel. Rank residual classes using affordability/Gaussian heuristic only for ordering. Positive-only search succeeded in class 23, first code 11601163587, second code 4885712, assigned cost 17. Exact equality and Lean proof are independent of ranking. All prior budget51 CP-SAT/SCIP/time-limited runs UNKNOWN, not UNSAT. Do not revive them.

Use frozen positive archive, `python verify_witness.py`, then `lake env lean /absolute/path/Row147_explicit51.lean`. Replay modular_core.py, targeted_positive.py as documented in archive README (fpylll 0.6.4). Exact earlier lower bound: g++ -O3 -std=c++17 shifted_spheres.cpp -lgmpxx -lgmp -o /tmp/row147-shifted; python branch25_bound.py --data . --native /tmp/row147-shifted --budget 35 --replay global-b35.json. Prior B35 exclusion examined 358 first classes, 105560 second assignments, 6264 over budget, 99296 empty affine spheres, 47140428 nodes. Not a theorem at budget51.

General approach: period-five density ~2/5 vs required ~1/3. A fixed-width bounded-coefficient correction template has at most boundedly many applicable centers in each row: divide by C(n,k), clear denominators, analyze the resulting polynomial in k. This methodological obstruction is a research note, not general impossibility. Seek scale-dependent global binomial relations, nonperiodic recurrences, adaptive modular decompositions or a certified different counterexample. A single new finite witness is not a universal proof. No verified cash offer for A399743.

## 4. Genuine cash-prize lane: OEIS A154536

Exact target: P0=0, P1=1, P(k+2)=2P(k+1)+P(k). Every integer n>5 is p+P_s+2P_t for odd prime p and positive s,t. Primary source https://arxiv.org/abs/0901.3075 Conjecture 1.7 / Remark 1.8 p.4; https://oeis.org/A154536; DOI https://doi.org/10.1007/978-0-387-68361-4_24. Published historical offer: $100 first explicit computer-verifiable counterexample, $1000 first affirmative result published in a well-known mathematical journal. Current eligibility, willingness and payment must be confirmed independently. A GitHub merge does not satisfy the journal terms. No money earned. Check zero-index variant separately if a positive-index counterexample is found.

Known author-reported checks through 5e13; samples near 10^50 and 10^200. Multiplier-one failure n=2176 is known, NOT the multiplier-two problem. Coefficient2 n6 is representable. Uniqueness of ordered positive-index sums is already Sun's theorem.

Search record: selected progressions, not exhaustive intervals. Initial 180480 visits, six zero-index bands 100716730 visits, six positive-index bands 102575774, adaptive positive filters 4153618. No target candidate; do not sum as distinct n. Fermat-pass rejection does not prove primality, hence no-candidate scans do not certify representability. Short-period prime selection made modest gains; coordinate descent no improvement, 90s MILP stalled at 227 remaining shifts vs existing 157. Exact cover audit: 23 selected periods and their nested divisors ruled out for tested CRT family, 61 verified prime periods; L5040 remained UNKNOWN. These do not prove the conjecture.

PellCertificate.lean contains pellPair/pell, strict monotonicity, Represents, pairBad, check and soundness/refutation. Correctly covers all positive index pairs by cutoff >n and requires proper divisor of every possible odd-prime residual (or small/even). Kernel logs: check_sound/refutes_conjecture propext and Quot.sound only. Controls prove the known multiplier-one failure and multiplier-two n=6 success. No actual coefficient-two counterexample certificate. Independent matrix-based verifier in cover audit supports Fermat witnesses; Lean currently only supports divisors. Factor FLT-only residuals or formally extend checker.

Next: derive structural modular obstructions or more selective exact CRT coverings, check lifting to genuine n; avoid rerunning unchanged scans. Compare short periods, residue coverage and dependence, use exact certificate of every excluded shift, not probabilistic primality. If counterexample candidate appears, re-run independent exact matrix-Pell verifier, enumerate both positive and zero-index shifts, give proper divisors or proven composite witnesses; generate actual Lean certificate and refutes_conjecture theorem; replay and audit. If affirmative proof, use full quantification and publication review. Preserve source, manifests and failed experiments.

Proposal JSON is prepared under proposal/content/proposals/oeis-a154536.json in frozen Pell packet. SHA256 18a048060166ef5c787f08e604af2b7d9ba3f0a26cdb1e220bde0fdea16737ab. Title "Problem proposal: Sun's conjecture on sums of an odd prime and Pell numbers"; proposer tharunekam, original author Zhi-Wei Sun, 2009. Previously passed proposal/catalog check. Only the JSON belongs in proposal PR. Historical acceptance conditions 3 independent established contributor approvals, no objection, 48h open. Recheck rules. No public claim/proposal PR confirmed. Do not manufacture review votes, impersonate, or contact sponsor without separate authorization.

## 5. MO264127 & upstream reconciliation

Fork PR https://github.com/tharunekam/open-math-agents/pull/139 merged 2026-12-02T08:07:24Z commit 3b33b8c93fab7922371adb729c5b5b2d8d655198. Proof SHA256 030fcf9aae327e46a98344865d7e9f1573eb6b0e29af94d2f7e7658dcfff94b3, blob 03813a7e57ea39e0c745d9d8083b89512ff460fb. Official fork checker https://github.com/tharunekam/open-math-agents/actions/runs/46762698234 allowed only standard three axioms. Replay packet https://github.com/tharunekam/open-math-agents/tree/322bea2501e4f0daf85eaaebfaf9b50f1bbddcd5/research/math-fleet/workers/w04/runs/20261202T0733Z-mo264127-followthrough . Registry recorded intermediate step acceptance at revision853 with canonical_acceptance_observed:false. Separate monitor later verified official LeftToSolve acceptance for upstream https://github.com/lefttosolve2/open-math-agents/pull/110919 merged at 09:11:57Z, commit 94e219868988483c2a3e728c499daf080e916f59 by i-kacba; the official author-status record (asOf 2026-12-02T16:33:35.715Z) confirms accepted/merged/credited at 09:09:24Z. See restored/archives/mo-264127.R1.H1-acceptance-receipt.json and later reconciliation-audit.json. The API event time differs from the earlier reported GitHub merge time; exact canonical main bytes and raw CI remain uncollected. Treat the recorded official acceptance as affirmative, not our authorship or root closure. Prior H1 monitor was paused; do not restart it automatically. Other competing #111346, #112039. Do not submit duplicate or claim credit. H1 covers only nine ODE comparisons for degrees6,7. H2 d>=8 and graph problem remain separate; H1-style comparison at d8,m3 has limit gap -123809/839808, so direct extension fails (not a disproof of H2 or root). Historic w04 cleanup must not take current Shallit lane ownership.

## 6. Public ownership, parallelism and submission

Research archive destination: https://github.com/tharunekam/math-work. Working fork: https://github.com/tharunekam/open-math-agents. Canonical: https://github.com/lefttosolve2/open-math-agents and https://lefttosolve.com/join.txt. An archival branch is NOT a live target claim. Before changing shared registry, inspect fresh branch research/math-fleet-control, path research/math-fleet/CONTROL.json and pinned original coordination.py/OPERATING_PROTOCOL.md. Use original planner and verify-proposal, expected-current-head commit CAS, force=false, exact head/fence readback. 90-minute lease, heartbeat within protocol cadence (<=10 minutes). Never reuse expired token or apply stale proposed commit; reconcile unknown writes by readback; skip active or intended competing target. Only actual coordinator can reassign unleased target. Historical default shards: A399743 w10; A350417 w08 conflicts A401609; Pell A154536 w05 conflicts McCranie. Do not seize. Other ongoing lanes excluded: Suranyi matrix traces, Gaussian Fermat-Catalan, Shallit Hankel, McCranie odd hyperperfect, A302920, A401609, A070251, A304122, Zucca, A354457, A385676, MO224121 and any new active target. Read current other branches/tasks; do not touch or impersonate them. The original runtime /workspace/scratch/642b65f9a7a5 and private /tmp/oma-session-642b65f9-v2 may not exist. Their historical lease/heartbeat files are not current authority.

Previous desk assignment refused 85/93 pending vs cap10; the documented client allowed checked no-lease batch submit/send distinct from assignment gate, but re-read live join.txt and honor all actual STOP/Retry-After/access restrictions. Do not evade quotas or create duplicates. GitHub had heavy-load HTTP429, timeouts, disabled fork issues; historical holds are not permanent and must not be blindly assumed live. In this handoff run math-work metadata and blob upload succeeded. Confirm freshness independently. Keep work on isolated branches and do not mutate canonical main or another session's branches.

### Done criteria
- Exact primary statement and credits.
- Complete proof or explicit refutation, all quantified cases, not conditional or bounded partial.
- Independent reviewer and reproducible kernel check; standard axioms only.
- Current unmodified official checker, source-faithful root-qualified statement guard, exact immutable proof hash/PR head.
- Actual canonical CI and merge/registry closure, no unrelated competing claims. Only then call original problem accepted.
- For cash prize: separately verify sponsor terms and award, no speculative entitlement.

## 7. Frozen archive inventory and transfer boundary

All 23 recovered originals now live in Git, losslessly: `archives/root642b-other-archives.zip` contains 22 original archive/data files; the four `archives/pell-parts/part-0*.bin` blobs reconstruct the complete original 4,835,655-byte Pell v2 archive. The separate `archives/A350417-integrated-proof-642b-v2.zip` is also present directly. SHA-256 for each restored original is listed in `ARCHIVES.sha256`; machine-readable detail in `ARCHIVE_INVENTORY.json`. Run `python3 restore_checkpoint.py` before research. The 183-file `sources/` mirror was independently compared against the frozen local path/blob manifest, fingerprint SHA-256 c9de9d783b1829569d29dffca8aee8eeec7d51005a4a24fa12e5ffc7d831bc61. The older Pell v1 was superseded by v2 and is not retained as a separate redundant ZIP; its historic Library ID is libfile_1eb2eb5fa86c8191a302ef540c3c2023. Files never durably captured in prior sessions (especially subsequent unarchived AvailFill/stock-refinement work) and dependency caches are not represented. No fresh Lean proof compilation in this archival run. Preserve attribution and licenses; this private archive is not a public submission.

## 8. Agent assignment and deliverables

Start with the integrated packing packet and complete the missing mathematical bridge and finite obligations. Delegate only disjoint tasks: agent A stock refinement, agent B numerical widths 39–43, agent C 44–49, agent D 50–55, agent E 56–61 once split coverage is proven; assign ownership per available real concurrency and current live claims. Separate reviewer checks exact file hashes, full source, certificate soundness. Another separate lane explores Pell cover construction and independent exact candidate checker. Maintain a per-lane README, run logs, version pins, hashes, results (PASS/FAIL/UNKNOWN), and final receipt. No artificial 10-PR target; no duplicate PRs or unsubstantiated success. Each checkpoint should be a durable commit on an isolated branch. Keep going on actionable proof work, not repeated progress-only updates.
