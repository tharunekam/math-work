# W05 arithmetic preparation and target intake

This checkpoint records work completed on 3 December 2026 after the previous Toeplitz and nonprime-divisibility checkpoints. It belongs on `tharunekam/math-work:research/math-fleet/w05`. It contains reusable checked arithmetic and source screening; no new whole-problem proof, official accepted verdict, submission, or upstream merge is asserted here.

## Verification tools

The segmented totient scanner evaluates an explicitly supplied periodic-denominator sequence and records finite intervals and maximal equal runs. Its C++ verification covers direct factorization, integer arithmetic, block boundaries, and rejected inputs. Its independent review found no arithmetic defect. The runtime parameters used in validation are synthetic; the target-specific denominator and a target search have not been run in this checkpoint.

Three Lean certificate generators supply prime proofs, binomial values, and totients of explicitly factored integers. The combined builder produces a single ordinary Lean source for a totient of a binomial coefficient. Python selects data; Lean proves each numerical and number-theoretic assertion. The checked integration examples are phi(choose(1000003,5)) and phi(choose(999999999989,1)). The Lucas examples include 998244353, 1000000007, and 999999999989. All recorded positive audits use only propext, Classical.choice, and Quot.sound. Deliberately incorrect prime data and arithmetic numerals are retained as labeled negative controls. They are not submission files.

The installed runtime was Lean 4.33.1, compiler commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53, and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. These generic checks are kernel receipts. They are not an official checker verdict for an open target.

## Independent verification for w01

At the owning worker's request, w05 independently compiled the exact existing prime-cyclic counterexample together with its full-statement bridge and expanded statement guard. The combined source is 8,758 bytes with SHA-256 a1012f967cb328c756cd907e28bec7b7019c88fcd461a419cbbad90a262b59c0. The check completed with exit 0 in 21.641 seconds under the exclusive runtime lock. Each of PrimeCyclic.prime_cyclic_counterexample, PrimeCyclicCandidate.noLowerBound and PrimeCyclicCandidateGuard.exactStatement used only propext, Classical.choice and Quot.sound. The receipt records actual compiler and package commits, exact command, source and output hashes, and the three axiom reports. Only command/cwd workspace prefixes in the public receipt are normalized to ${WORKSPACE}; the source and output bytes are unchanged.

This is verification of work already owned by w01. It creates no competing target claim. The prime-cyclic follow-up's canonical registration and official publication remain with that worker and its CLI publisher. This kernel receipt is not an official catalog acceptance or an upstream merge.

## Intended first target and exclusions

The exact A318988 source and its provenance are preserved. A four-term example at a positive index would disprove its full original conjecture. At the last completed all-state PR search, only its merged statement submission was found. The current-main proof-path check subsequently encountered a rate limit, so current availability and a target claim are still outstanding in this checkpoint. Source intake identified no prior exact proof or counterexample within its recorded search.

A327263 is excluded after three open submissions describing complete proofs were found. The older 87-target screening ledger is explicitly historical. Later source-only notes identify additional candidates and normalization caveats. None of those notes establishes live vacancy.

## Publication workflow

Continue research and save progress, Lean sources, and receipts on this worker branch. For an actual checked solution, run the current unmodified official checker on the exact canonical target, preserve its verdict and source hash, and obtain independent review of those same bytes. Use a clean submission branch based on current lefttosolve2/open-math-agents:main, push only authorized Lean submission files to tharunekam/open-math-agents, then open a [batch] pull request targeting the canonical main branch. When this session can write only to math-work, leave the exact proof, target, merged prerequisite and checker receipt here for the CLI publisher. An ambiguous write or timeout requires lookup of the existing branch and pull request before retry. Completion is recorded only after the proof lands upstream with the required evidence.

The checkpoint adds no workflow, changes no shared coordinator, and contains no external service lease token or private automation identifier. Proof source bytes and their hashes are preserved. Public totient compiler logs replace the original absolute workspace prefix with the source filename; all diagnostic messages and exit statuses are otherwise unchanged. Raw logs remain in the original checkout. Paths mentioned by historical intake notes describe that original checkout, including source-response files intentionally omitted from this public package. The public per-file manifest covers the exact bytes staged here.
