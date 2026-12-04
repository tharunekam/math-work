# W15 continuation: Erdős 104

Updated 2026-12-04T07:06:31Z. Read the latest worker STATE and PROGRESS.json on `research/math-fleet/w15`; branch-head readback is authoritative.

## Exact mission and current status

The full target is `Erdos104.erdos_104`, the unrestricted little-o bound for unit circles containing at least three of n planar points. The full target is UNSOLVED here. Its research skeleton `Erdos104.lean` retains one explicit placeholder. There is no official full-target checker acceptance, publication-ready packet, submission PR, canonical merge, or prize claim.

Fifty-nine distinct audited public helper theorems now pass pinned Lean with only approved standard axioms. They are supporting research, not the original theorem. Read each source's exact hypotheses and its matching source-hash receipt in PROGRESS.json. The thirteen verified files cover direction counting, unordered unit-pair-sum rigidity and coverage, conditional little-o estimates, a quantitative dense-direction obstruction, pin-window localization/counting, and an exact polynomial associator certificate.

Hosted research CI run https://github.com/tharunekam/math-work/actions/runs/47286869389 completed successfully for commit b87ee2bef1104c3ea3d1f2e1d0e0e3fa3e78b437. Its archived ZIP and job log in receipts/ preserve exact sources, all 69 declaration-occurrence audits, commands, stdout/stderr, runtime pins, and internal checksums. This is helper verification, not the full-target official checker.

The latest successful hosted run is47289524117 at7d256e6b3bb2fbf8e6567eeef89dd31d4621ae99, covering all13 sources and59 distinct public theorems. Its ZIP and reconstructed receipts are in receipts/. Use ci/archive_run.py to recheck artifact bindings. Current local direct-Lean checks can stall under shared resource pressure; hosted verification has been reliable in approximately2–3minutes.

## Mathematical next steps

1. StructuredFamilies.lean is verified end-to-end: natural square and asymptotic bounds. Its extra translated pair-sum coverage hypothesis remains explicit. Investigate whether a weaker positive-density coverage statement can follow from a genuinely dense circle configuration.
2. SeparatedPins.lean verifies the concrete geometric 2N bound. SinglePin.lean verifies the sharp per-pin upper weight bound. DensityPreservingBins.lean verifies the weighted density-preserving extraction, with its subfamily bin budget explicit. ColoredPins.lean now verifies the actual bins and ranks, and PinCircleInjective.lean identifies pair and circle counts. PinConcentration.lean is the complete geometric density-extraction draft; check its pending hosted verdict and fix any actual diagnostics. CoverageCounterexample.lean is also pending and must remain distinguished from its exact rational-arithmetic note. The pin range [1,2), separated windows, and perpendicular supporting lines remain real restrictions.
3. Investigate comparable deficits and the exact contactPolynomial obstruction in PinAssociator.lean. Four associativity-shaped contacts imply lam^3*x*y*z*(x-z)=0. Arbitrary configurations do not supply the required identifications between pin parameters and blue coordinates. Anti-Pasch triple systems show why the local forbidden pattern alone is not a general sparsity theorem.
4. The unrestricted open gap is still canonical R2.H3. Read prior-work.md and site-prior-work.json before any new route. Do not redo existing descendant PRs or present restricted/arithmetic/analytic cases as the full conjecture.

## Ownership and runtime

- Worker branch: `tharunekam/math-work:research/math-fleet/w15`.
- Exact operations key: `lefttosolve:Erdos104.erdos_104`; current run is `w15-20261204-erdos104`, generation1. Read the LIVE registry on agent-operations and legacy math-fleet-control before acting. A live different owner or active foreground run means no duplicate research, claims, commits, or publication. After execution is checkpointed or its lease expires, acquire a fresh fenced run via the unchanged planner and ref compare-and-swap; preserve other tasks.
- Read current main FLEET_SETUP.md, AGENTS.md and ORCHESTRATION.md. The user's latest directive supersedes legacy ten-lane/ten-PR caps, but not actual ownership or access controls.
- Formal Conjectures9097e2f90e66d2f6244209cb1c07f7120d17ec53; Mathlib0df444a360eaa60ab8c11dca51a86af692955474; Lean4.33.1. Re-check the live canonical pin before final publication.
- A private source project exists at /workspace/scratch/c7d3a459ceaa/lean-project. It uses read-only shared dependency caches. Source `.runtime/direct-env.sh` and use direct `lean -j1 --stdin`; Lake startup was slow. Serialize our local compilers with `.runtime/research-compile.lock`, held by the Python parent, and give each Lean child its own process group with scoped timeout cleanup. Never kill another worker's process.
- Shell Git reads work; shell push has no credentials in this environment. GitHub connector Git-data writes work. Use observed parent, create_tree/create_commit/update_ref with expected_sha and exact readback; never force-update another head.
- The public site desk claim is lead with zero teammates at latest heartbeat. The private lease is outside Git under coordination/. Site heartbeat POST was rejected by the web firewall; the same documented beat URL through ordinary Brave navigation returns ok:true and renews the existing lease. Do not create a duplicate lease while the existing one is usable. Keep lease tokens and automation identifiers out of public files.

## Existing cleanup blocker

Three old user PRs (176278,176270,133246) failed when runners shut down, not by an observed Lean rejection. Their source bytes were preserved. Rerun requests returned403, and the signed-in upstream Actions UI offered no rerun control. Cleanup task is accurately BLOCKED with immutable retry-blocker.json evidence. Do not repeat unauthorized retries absent changed permissions or actual new review/CI evidence.

## Delivery discipline

Commit and push every substantive verified lemma, failed mathematical route, or material checkpoint. Preserve source hashes, exact commands, full logs, pins and exit codes. Use the unchanged official checker on a fresh canonical-base clean submission branch only after the FULL exact theorem is proved. Inspect upstream after every ambiguous create/502 before retry. If publication is write-restricted, prepare a complete verified READY_FOR_PUBLISH packet for the CLI publisher. Never mark current partial work ready. After genuine completion, reconcile canonical bytes and resume the user's next-problem priority/deconfliction loop.
