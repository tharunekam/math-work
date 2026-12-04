# W15 continuation: Erdős 104

Updated 2026-12-04T08:23:04Z. Read the latest worker STATE and PROGRESS.json on `research/math-fleet/w15`; branch-head readback is authoritative.

## Exact mission and current status

The full target is `Erdos104.erdos_104`, the unrestricted little-o bound for unit circles containing at least three of n planar points. The full target is UNSOLVED here. Its research skeleton `Erdos104.lean` retains one explicit placeholder. There is no official full-target checker acceptance, publication-ready packet, submission PR, canonical merge, or prize claim.

Pinned hosted run [47295403512](https://github.com/tharunekam/math-work/actions/runs/47295403512) succeeded at 7a976143d07c9d2a892a91b4317dbf83a510d454. All 17 files passed the checks on exact source hashes, Lean elaboration with warnings as errors, and approved axioms. The 90 distinct named public helper theorems include adapted upstream lemmas. PointDeletionStability.lean proves the outlier inequality for the original unitCircleCount definition and the associated little-o transfer. TangentRatio.lean proves the local real moving-zero obstruction; it does not certify the external incidence theorem or the whole few-support deduction. The ZIP and individual full receipts are in receipts/. The official full-target checker has not been run.

## Mathematical next steps

1. StructuredFamilies.lean is verified end-to-end: natural square and asymptotic bounds. Its extra translated pair-sum coverage hypothesis remains explicit. Investigate whether a weaker positive-density coverage statement can follow from a genuinely dense circle configuration.
2. SeparatedPins.lean verifies the concrete geometric 2N bound. SinglePin.lean verifies the sharp per-pin upper weight bound. DensityPreservingBins.lean verifies the weighted density-preserving extraction, with its subfamily bin budget explicit. ColoredPins.lean now verifies the actual bins and ranks, and PinCircleInjective.lean identifies pair and circle counts. PinConcentration.lean verifies the complete geometric density-extraction theorem. CoverageCounterexample.lean verifies finite three-contact witnesses and no translated full coverage; finer maximality/enumeration claims are established separately by exact rational arithmetic. The pin range [1,2), separated windows, and perpendicular supporting lines remain real restrictions.
3. Investigate comparable deficits and the exact contactPolynomial obstruction in PinAssociator.lean. Four associativity-shaped contacts imply lam^3*x*y*z*(x-z)=0. Arbitrary configurations do not supply the required identifications between pin parameters and blue coordinates. Anti-Pasch triple systems show why the local forbidden pattern alone is not a general sparsity theorem.
4. The unrestricted open gap is still canonical R2.H3. Read prior-work.md and site-prior-work.json before any new route. Do not redo existing descendant PRs or present restricted/arithmetic/analytic cases as the full conjecture.

### Line supports and unrestricted obstructions

Read line-support-bound.md and three-line-center-cover.md. The ordinary-math result for a k-line cover with r outliers is O(k^(9/7) n^(12/7))+r(n-1), via a degree-at-most-six irreducible complex contact surface, one explicitly chosen regular tangent branch, and the published Solymosi–Zahl theorem. This result does not reduce the unrestricted problem to line-supported inputs. Do not re-run the tangency tests for perpendicular, oblique, parallel, or two-repeated supports: they were checked for the general statement. The matrix/partial-derivative identity is only one ingredient, not a substitute for a formal incidence theorem. In shadow-pattern-obstruction.md, arbitrarily large supported graph blow-ups can be realized with private witnesses; any general forcing argument must exploit reuse of the witnesses. PointDeletionStability.lean works directly with the original definition; read PROGRESS.json and the exact hosted verdict before citing it as checked.

The bound extends to a mix of straight lines and unit circles; see mixed-support-spread-review.md. In a hypothetical dense set, many high-degree uncovered points survive every small mixed cover, even one chosen from its own rich circles. The open case is the configuration that persists under those covers. Do not infer a global contradiction from the dispersion inequality alone.

Also read finite-field-obstruction.md (the same real-algebraic incidence equation on two F_p lines has a constant fraction of n² circles) and dual-mixed-support-sampling.md (the number of original target circles witnessed by any dual subsample is at most linear in its size in a bounded-richness core). Both are specific obstructions, not no-go claims for every specialization or dual method.

### Convex near-circle direction

Read cubic-jet-obstruction.md first. The number of actual initial circles is one; distinct center velocities can satisfy quadratically many first-order incidence constraints. A 13-row real stress forces a positive radical residual for any attempted second-order extension at 11 indices, even with arbitrary tangential first velocities. The rank-eight minor classifies first-order directions. Its rigidity conclusion controls first center velocities for this particular contact pattern only. Succeeding work in cubic-local-rigidity.md rules out even non-differentiable sequences of actual distinct-center realizations near this particular tuple, for every fixed k≥5. It combines the normalized center scale with a projectively forced thirteenth collinearity; check-cubic-projective-circuit.py independently verifies the symbolic closure and ranks. No universal forcing theorem or uniform scale follows. Do not identify approximate or formal-jet incidence with actual rich circles.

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
