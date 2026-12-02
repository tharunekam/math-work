# Execution handoff — start with evidence, not a new search

This is the next-agent runbook for the two existing targets only. Original AGENTS.md, HANDOFF.md, STATUS.json, MISSING_ARTIFACTS.md and PRIZE_AND_ACCEPTANCE.md remain authoritative for ownership, source provenance and completion gates. The private archive is not a shared lease.

## 1. Bootstrap in a persistent authenticated execution environment

```bash
git clone --single-branch --branch research/shallit-suranyi https://github.com/tharunekam/math-work.git
cd math-work
python3 tools/verify_recovery.py --restore ../math-work-recovered
python3 research/suranyi/verify_archived_witness.py
```

Use Python 3.9+ and Git. These two commands need no network after cloning, do not compile Lean, and do not make shared writes. The verifier restores the exact immutable recovery commit, validates all 73 tracked files against the 72-entry manifest and manifest coverage, and checks the three original archives. It refuses changed bytes or an existing destination. The witness checker proves the recorded integer arithmetic, not the Lean kernel result. Compare with the committed audit receipts; do not claim recovery of missing files merely because these checks pass.

## 2. Resolve the only missing-artifact/ownership gate

In the actual originating persistent workspace, run the existing read-only exporter:
```bash
python3 tools/recover_suranyi_handoff.py --root /tmp/math-fresh-8d35-yhb1brft --coordinator /tmp/claim-8d35 --output suranyi_verified_handoff.zip
```
Preserve the output on a new private namespaced recovery branch. Verify its manifest and expected frozen 19 files/33303 bytes, source hashes and checker receipts. Inspect context files for credentials/private information before archival. Do not push the mixed original root checkpoint to the public fork. Request the latest Shallit tree and SESSION/coordination handoff from its actual owner; record exact source hashes, manifest, current live owner and remaining tasks. Do not treat the absence of a workspace or an expired historical lease as permission to duplicate work.

If access genuinely cannot be restored, arrange an explicit exclusive handoff with the authorized coordinator and recover or rebuild the missing formal source using the exact witness, not new counterexample searches. No reconstructed file inherits the old receipt. Build in a persistent isolated runtime using current canonical pins, run strict kernel and imported exact-type/axiom checks, then the unmodified applicable reference checker. Record complete logs and hashes. The current archive session has no pinned Lean executable, Mathlib cache or original root and has not performed this step.

## 3. Suranyi: finish the solved mathematical result

- Read the source proposition and exact ordered witness in research/suranyi/COUNTEREXAMPLE.md and the new reproducible replay. The source is all complex Hermitian positive semidefinite matrices, all m>=2 and N>=1, given-order product; no normalization.
- The explicit witness is already enough to refute the entire conjecture. Do not chase smaller m or new positive-definite families.
- For any necessary formal reconstruction: define exactly the source universal proposition; instantiate m=8,N=2; use positive diagonal X and the two real rank-one outer products as Hermitian PSD matrices over complex numbers; show the exact finite sums, powers and ordered product in the actual pinned Matrix API; derive contradiction by the strict positive integer violation. Independently restate the entire target and apply the disproof, inspect #print axioms. Do not substitute a statement only about real matrices or only this fixed tuple for the negation of the original proposition.
- Preserve all new proof sources and receipts on private GitHub. The historical unregistered draft statement has an admitted main conjecture; do not import that admission into the solution. Do not mistake the old local checker verdict for official CI.
- The result was unregistered at discovery. The current public proposal rules are for genuinely open problems. Do not submit the stale unresolved proposal. Obtain a permitted maintainer curation path after fresh ownership/collision checks; publish only the approved full-result material, with exact source reference and honest status. No unsolicited nonconforming issue/PR, no fabricated problem ID, no self-votes.
- Record the canonical PR URL, exact head, official CI receipt and canonical merged=true independently. No verified prize for this target.

## 4. Shallit: solve the full cash-prize question

Read the detailed mathematical frontier and latest original-root checkpoint rather than restarting enumerations. The target is the literal integer coding 1,2,3,4 of the fixed point 1->12,2->23,3->14,4->32, every shift k>=0 and order n>=1. The main unresolved predictor/index classification is sufficient for a proof, not known. Use the least-singular-order argument only if all dependencies are proved. A nonsquare D|g^2 example would refute an auxiliary classifier, not necessarily the original problem.

Under confirmed exclusive ownership, pursue a genuinely new central deduction or an exact singular witness. Preserve a source-faithful exact kernel certificate (not modular singularity); the recovered certificate checker is a convenient independent replay. For a positive proof cover all k,n and formalize the whole proof. Finite ranges, previously checked auxiliary lemmas and one-residue or circulant families cannot establish completion. Retain original coding, exact proof, checker versions and all receipts.

## 5. Publication and prize gates

Follow the current https://lefttosolve.com/join and https://lefttosolve.com/propose after refreshing actual permissions, shared CONTROL and duplicate checks through the sole coordinator. The private archival branch does not change shared state. See audit/source-and-routing-20261202.md for the current public source/routing check. Prize adjudication is separate from site acceptance: prepare the exact offer, complete independently verified proof and legitimate attribution; verify current eligibility, novelty and the issuer-approved claim process. No email or public post without authorization. No award asserted before an actual response.

Every new research milestone should be committed promptly to an isolated private branch with immutable source hashes, actual test receipts, owner status, exact next action and separate canonical/prize milestones. Continue with substantive work; do not repeat unchanged status-only checks.
