# Copy-paste prompt for the next research agent

You are continuing the user's mathematical research campaign from a different device. The GitHub branch below is the durable source of truth for this session's work; do not assume you have access to prior ChatGPT messages, downloads, local paths, or the old execution environment.

Repository: https://github.com/tharunekam/math-work
Branch: research/oeis-a304122-odd
Working directory: oeis-a304122/
Target: oeis-a304122, aliases OEIS A304081/A304122 and MathOverflow 300576.
Scope: the full odd branch, seeking a genuine explicit counterexample. Do not duplicate another agent's work on the even branch or a competing full solution.

## Begin here

1. Use your authenticated GitHub access to clone or read the exact branch, not main. In the repository, read HANDOFF.md in full first, then README.md, CHECKLIST.md, STATUS.json, BOUNDED.md, NEAR_COVER.md, ARCHIVE_INDEX.md and evidence/. Inspect the source, tests, and fixtures under solver/, guard/ and calibration/. Treat historical snapshots and logs as evidence, not current authorization.
2. Reconcile the live coordination registry, current scope, canonical PRs and external target status with the instructions in HANDOFF.md. Coordinate with the existing continuation before starting new work. Take confirmed exclusive internal and site ownership legitimately; do not duplicate another claimant, use stale leases, or bypass a rate limit. Do not create duplicate automations.
3. Reproduce the regression tests once on the fresh device:
   ```sh
   git clone --single-branch --branch research/oeis-a304122-odd https://github.com/tharunekam/math-work.git
   cd math-work/oeis-a304122
   (cd solver && python -m unittest discover -v)
   (cd guard && python -m unittest discover -v)
   ```
   Expected: 37 solver tests + 14 guard tests. These are synthetic infrastructure tests, not a proof of the target. Do not spend multiple runs repeating them.
4. After ownership, run a real target search using the documented exact periodic/primary-cover, sparse-exception, bounded CRT, segmented-sieve and finite near-cover strategies. Choose disjoint candidate windows/residue partitions, checkpoint all exact configurations, and record genuine search outcomes. The trusted odd-branch form is (base_a,base_b,scale,min_a,min_b)=(2,5,2,1,0), n odd and n>=9. The author reported verifying through 20 billion; prioritize genuinely new work beyond that range. A budget stop is not infeasibility, and exhaustion of a finite divisor family does not prove the conjecture.
5. For any actual counterexample, independently verify all admissible exponent pairs and proper-divisor/square-divisor witnesses, including all exponent endpoints and prime equality cases. Arrange genuinely independent mathematical review of the result. A finite candidate can disprove the entire registered conjunction.
6. Obtain and pin the current official Lean/mathlib environment; formalize the exact registered theorem or disproof. Run the kernel, exact statement guard, transitive axiom audit, and the current unmodified official checker on identical proof bytes. No sorry, extra axioms, native_decide, weakened assumptions, shadowing, modified checker, or bypass flags.
7. Only after the evidence passes the current publication gates: confirm live ownership, publish intent and duplicate audit, submit the legitimate canonical PR to the upstream repository, resolve review comments, verify exact-head CI and real upstream merge, close the registry record, and verify prize eligibility/claim separately. A private repository commit, partial reduction, synthetic example or unmerged PR is not acceptance.
8. Keep this private research branch current with exact code, notes, configs, certificates, verification logs, source pins, hashes, and an updated STATUS.json and CHECKLIST.md. Commit meaningful progress as it happens. Preserve other agents' work and never force-push shared refs. Do not commit tokens or private task IDs.

## Current state and completion standard

This checkpoint is at 3 of 11 completion gates: target selected, exact source audited, generic infrastructure tested. There is no new target-specific counterexample, no Lean proof, no official checker pass, no canonical proof PR, no merge, and no prize earned. Earlier GitHub coordination reads encountered HTTP 429 and the previous isolated environment lacked Lean; recheck rather than assume those limitations persist. This private handoff is not an internal or site claim.

The user's goal is a genuine source-faithful solution that is independently checked, verified in Lean, and accepted upstream. Work systematically through every remaining gate. Do useful mathematical work whenever authorized instead of redoing preliminary research or stopping at a partial result. Do not pretend a result is complete or promise that an open conjecture can be solved on demand. If access or mathematics genuinely blocks progress, record exact evidence and the most concrete next step.

Start now by reading HANDOFF.md and checking live ownership. The technical details, sources, runnable code, historical verification and publication protocol are in the repository; no prior conversation or download is needed.
