# Erdős 77 / w16 continuation

## Exact mission and current status

The owned target is `Erdos77.erdos_77` at https://www.lefttosolve.com/p/Erdos77.erdos_77. Its complete task is an explicit real value for the limit of `(SimpleGraph.diagonalRamsey k : ℝ) ^ (1 / (k : ℝ))`, together with the unconditional convergence proof. The original target is **not solved**. `Target.lean` still has two placeholders, one for the value and one for convergence. There is no upstream solution PR, official accepted verdict, or publication-ready full proof.

Work is durable on `tharunekam/math-work`, branch `research/math-fleet/w16`, under `research/lefttosolve/Erdos77.erdos_77`. Worker metadata is `research/math-fleet/workers/w16/STATE.json`. Initial ownership was committed at `4bd68a8c0f059098407971161c1331c0e01f3b44` after family-wide upstream/fork PR, remote-claim, and live-site checks. Follow the user's existing authorization to keep doing substantive research and to publish only a complete verified solution. Do not claim a different problem merely because this one is difficult.

**Current handoff:** read `NEXT_RESEARCH.md` for the first concrete experiment, `SpliceCriterion.md` for its exact statement and redundancy test, and `CHECKPOINT_INVENTORY.json` for the remote readback of all 14 accepted source/receipt pairs through SaturationCensus. `SaturationCensus.review.md` checks its endpoints and records a separate informal lopsided-lemma consequence. No foreground Lean process remains.

## Coordination before resuming

Read the latest branch and current `agent-operations:research/agent-operations/CONTROL.json`. The task key is `lefttosolve:Erdos77.erdos_77`. A foreground owner must not be duplicated. The original run ID is `w16-20261204-erdos77`, generation 1; use the live registry rather than assuming this record remains current. A later run may resume only after explicit release or expiry, using its own run ID and a compare-and-swap update that preserves every other task row. Respect any newer owner or checkpoint. Do not invent or commit a site lease token. A site lead claim was originally obtained, but its current liveness must be checked anew.

An hourly continuation is enabled for actual proof work, not periodic status commits. Scheduled runs must defer to active foreground ownership. Never create empty commits or mark partial helper work as `READY_FOR_PUBLISH`, `SUBMITTED`, or `MERGED` for the full target.

## Verified finite results

All sources below have independent fresh Lean checks with source hashes and complete logs. Their successful receipts are the authoritative record; older development failures are not final verdicts.

- `ThresholdCloning.Checkpoint2.lean`: exact joined-clone clique correspondence; complement preservation; every vertex of a graph with no avoiding extension lies in a smaller clique of each color.
- `CliqueDeletion.lean`: one-point-per-forbidden-set deletion, yielding a subset-size bound by a Ramsey threshold plus the number of forbidden cliques.
- `CommonNeighborhood.lean`: disjoint cross-adjacent cliques combine; common neighborhoods have smaller clique thresholds.
- `RamseyBounds.Checkpoint2.lean`: elementary finite Ramsey upper bounds, exact attainment of the defined infimum, minimality, arbitrary finite-set threshold statements, and existence of critical graphs.
- `RamseyBounds.Checkpoint3.lean`: additionally, normalized diagonal roots lie in `[1,4]` and admit convergent subsequences. This does not prove uniqueness of cluster points or convergence of the entire sequence.
- `checkpoints/coupled_moments_m2/CoupledMoments.lean`: exact ordered-tuple double counting and a coupled two-color integer moment inequality.
- `Support.lean`, SHA256 `69eb6126db0a175f54b4f768bd8c413cd1119aaa4bff7de024d2cd0a5d53c1f6`: self-contained integration of the finite components, with all deletion and common-neighborhood assumptions discharged using actual Ramsey numbers. For a graph on N vertices avoiding monochromatic k-cliques, s≥2, s≤k, and q∈ℕ, it proves

  `N*(N-1)^q ≤ 2^(q-1)*(2*(R(s,k)-1)*N^q + choose(N,s)*(R(k-s,k)-1)^q)`.

- `MixedPins.Checkpoint3.lean`: opposite-color pinning reduces both Ramsey targets, and exact q=1 and higher-q incidence identities connect mixed common neighborhoods to local clique counts. Both ordered-tuple identities hold at q=0 as well. The component is freshly verified.
- `MixedMoments.Checkpoint1.lean`: the closed finite recurrence with B=R(k-s)-1, plus the sharper A*N*(N-1)^q degree term for q>0. All generic incidence and deletion hypotheses are discharged.
- `ExtensionPatterns.lean`: exact arbitrary-neighbor-set extension characterization, local assignment-cover theorem, and universal no-larger-graph wrapper.
- `SaturationCensus.lean`: exact critical-graph census lower bound `2^n`, witness existence, and an old-edge-preserving graph extension when the smaller-clique census falls below the bound.
- `PatternCover.lean`: a finite uniform-family cover of all assignments requires at least 2^n sets across both families, including n=0.
- `RamseyCertificate.Checkpoint1.lean`: a reusable finite numerical certificate derived from the closed moment inequality, together with the explicit test instance `R(3) ≤ 6`. It has a fresh successful receipt.
- `CriticalCover.Checkpoint1.lean`, SHA256 `ed00db805f69117cf2c2d425ec4a3443cf77912f125f152a3e5b8895324d96c1`: actual critical-graph coverage, `2N ≤ n*(red n-cliques + blue n-cliques)`, and the stronger `2*ceil(N/n)` count when n>0, where N=R(n+1)-1.

The checked helpers use only `propext`, `Classical.choice`, and `Quot.sound`, with zero proof placeholders. This statement does not apply to the unfinished `Target.lean` skeleton.

## Current mathematical frontier

`CrossScaleReview.md` contains the fully written analysis of the separate-color moment method. With the trivial clique census and the classical Erdős–Szekeres off-diagonal profile, its leading-exponent criterion cannot improve the exponential base four. Exponential thinning does not remove that obstruction. Fixed/sublinear one-coordinate decrements give near-diagonal ratio consequences, but do not justify choosing a balanced branch in a later recurrence. No novelty claim is made; the s=2 consequence is weaker than a classical finite counting bound.

`independent_review.md` checks endpoint hypotheses and proposes mixed-color pins. A red s-clique S and blue s-clique T have a mixed common neighborhood of size at most `R(k-s,k-s)-1`. There is an exact incidence identity between these neighborhoods and the product of local red/blue clique counts. Critical coverage gives a lower bound, but the elementary upper bound on the mixed pair census is much too weak. The exact identity is now formalized; finding a useful weighted census estimate remains open.

The numerical certificate, complete mixed-pin identities, mixed-moment recurrence, extension interface, and abstract pattern-cover count are now freshly verified. The final SaturationCensus integration gate also passed, with seven axiom audits, zero warnings/errors and a fresh exit-zero receipt. Do not repeat these checks without a changed input or concrete reason. BiasedExtension.md contains a reviewed, as yet unformalized strengthening by nonuniform assignment labels; it remains a census lower bound and does not resolve the distant-scale gap.

`MixedPinsAnalysis.md`, independently reviewed in `MixedPins.analysis-review.md`, gives stronger counterexamples to candidate entropy and clique-extension estimates. The large random examples have full both-color vertex coverage, balanced degrees, and a small near-maximum clique census, but are proved one-vertex extendable. The grid example is locally extension-saturated, but not at maximum possible Ramsey order. These distinctions are essential: neither example disproves an estimate specifically about exact maximum-order critical graphs. This note is a written mathematical argument, not a Lean theorem.

`SaturationCensus.lean` proves that local one-vertex saturation forces at least `2^(k-1)` total monochromatic `(k-1)`-cliques. It specializes this to every actual critical graph, proves existence at that order, and supplies an extension preserving all old edges whenever the count is smaller. Historical `drafts/` snapshots are superseded by the exact canonical verified modules and receipts listed in STATE. Do not use drafts as publication candidates.

The decisive unresolved work remains an unconditional relation across separated diagonal scales that forces cluster-point uniqueness, and an explicit independent value for the limit. Adjacent-ratio control, compactness, an improved limsup bound, or conditional recurrence lemmas do not supply the missing result. The review also records the exact boundary-uniformity gap in a published convergence claim; do not rely on it.

## Toolchain and verification

`BUILD_HELPERS.md` explains module names and rebuild order. When combining critical coverage with mixed-pin modules, import `CriticalCoverIntegrated`, which uses the same frozen Support declarations. Avoid importing the older standalone RamseyBounds/ThresholdCloning modules together with Support, since Support already declares their contents.

Verified repository pins:

- open-math-agents base: `618a8ba165fb9d0097808c5bf546444d1790f289`
- Formal Conjectures: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
- Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`
- Lean: 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`

The worker's `toolchain/environment.json` records the original host paths. These paths may not survive another session; locate or reconstruct the pinned environment and adapt only the local development configuration. Do not modify the official checker or another lane's caches. The original workspace was `/workspace/scratch/82b69a118bf2`; the dependency cache was shared read-only, while source/build output directories were private.

`toolchain/lean_session.py` and its documentation provide a development-only persistent Lean server. It waits for version-matched diagnostics, completed file processing, and imported oleans. Its validation includes a clean theorem, rejection of a false theorem, and a clean correction. Warm edits avoid repeated import I/O. A fresh direct compilation remains necessary for each frozen milestone. `check_helper.py` captures direct logs and receipts; do not confuse this helper check with upstream acceptance.

For a complete candidate, fetch current upstream main, inspect its required pins again, place only the required Lean file on a clean submission branch, and run unchanged upstream commands:

```sh
python3 -I tools/lint.py proofs/Erdos77.erdos_77.lean data/catalog.json
OMA_FC=/absolute/pinned/fc OMA_CHECK_GIT_SOURCE=1 bash tools/check.sh proofs/Erdos77.erdos_77.lean /absolute/receipts/verdict.json
```

The upstream value-question protocol expects an explicit `OMA.answer : ℝ` and a theorem with the exact supported answer-substitution signature. Inspect the current upstream protocol before finalizing. Never exploit an imported answer placeholder, theorem assumption, `sorryAx`, a custom axiom, or a weakened signature as a proof of the original statement.

## Durable progress and publication

Commit and push substantive verified lemmas, research derivations, counterexamples, and reproducibility fixes immediately. Use guarded ref updates against the current own-branch SHA and inspect a failed compare-and-swap before retrying. Update STATE with exact helper scope and the still-open full goal. Preserve complete source hashes, commands, toolchain commits, logs, and exit status.

Only a complete exact solution can enter the upstream PR workflow. After a PR-creation timeout or HTTP 502, inspect upstream PRs before retrying to prevent duplicates. If full proof verification succeeds but the session cannot publish, commit the complete clean submission, exact base and target path, checker receipt, and ready-to-post title/body as `READY_FOR_PUBLISH`. That status is not appropriate for the present helper-only progress.

## Successor run: vertex-pattern replacement

Read [VertexPatternReplacement.md](VertexPatternReplacement.md). The new written proof links maximum order to a vertex-partition transversal bound at every smaller Ramsey scale and supplies an unequal-size local incidence lower bound. The endpoint-free pattern splice removes the old one-vertex term, but uniform independent reuse of deleted patterns has an exact duplicate-index collision floor at j=2. The next meaningful test is genuinely new feasible patterns or correlated rows, not re-running that failed uniform strategy. The new Lean draft remains uncompiled; all 14 previously verified helper pairs are unchanged. Parent remains open.

## Successor run: deterministic pattern-block packing

Read [PatternBlockPacking.md](PatternBlockPacking.md). The new packing condition checks every monochromatic clique of a template and replaces each pattern by an exact inner Ramsey avoider. The resulting two-pattern residual slack bounds (15),(16) imply cross-scale intersection rigidity (17). The C5 example proves strict strength over single-pattern tests; Paley17 finite checks expose the remaining budget deficit. This route avoids independent row collisions but has not constructed a near-budget pattern at separated scales. The new Lean draft is not compiled. All 14 prior verified helper pairs remain unchanged, and both parent holes remain.

A scoped hosted helper check has now actually started: [run 47331396081](https://github.com/tharunekam/math-work/actions/runs/47331396081), exact workflow head `198f9f48105a1077f8e31c05cd31468db4d0fb07`. It checks Support plus the three pending drafts against the frozen Formal Conjectures, Mathlib, and Lean pins. At readback its status was `in_progress`; no compiler acceptance has been observed. Inspect `PatternCapacity.hosted-request.json` and actual compiler logs before changing any verified-helper designation. Do not duplicate a still-active check. The exact committed finite Python test was executed again and its script/log Git object IDs and SHA-256 values are recorded in that request.

## Successor run: balanced-pattern obstruction and compiler repair

Read [BalancedPatternObstruction.md](BalancedPatternObstruction.md). The finite size inequality (18) excludes all balanced residual caps >= m-1 along a limsup subsequence for m=ceil(.95k) and deletion budget R(m,m)-1. This rules out one concrete selection strategy, not every multi-template or asymmetric strategy. The [hosted diagnostic receipt](HostedHelperCheck.run47331396081.json) records the actual prior run: Support passed; all three drafts failed. Changed proofs address the reported errors and add the finite size obstruction. Recheck changed sources via the existing pinned workflow before calling them verified. The original target remains open.

## Successor run: weighted-template census and partial hosted acceptance

Read [WeightedTemplateCensus.md](WeightedTemplateCensus.md). Exact hosted run 47340040325 passed SpliceCovariance and VertexPatternReplacement, archived unchanged as verified helpers with receipt [HostedHelperCheck.run47340040325.json](HostedHelperCheck.run47340040325.json). PatternCapacity failed at the incorrect namespace; corrected and added weighted census (20). The packing dichotomy and common-neighborhood gate (21) remain written proofs. Parent remains open. No independent subagent available. Check the new scoped hosted run before promoting the remaining draft.

## Successor run: bounded-capacity concentration and verified PatternCapacity

Read [BoundedCapacityConcentration.md](BoundedCapacityConcentration.md). Run 47349937656 passed all four modules with 25 total audits; the unchanged PatternCapacity module is now verified (17 helper records). The new written estimate (23) forces almost all mass into bounded-capacity blocks if no macroscopic block exists, and gives the stronger one-color clone concentration on a deletion-limsup subsequence. The new finite mass draft has not yet passed a compiler check. Do not infer the parent theorem or conflate the k-limsup and m-limsup sequences. See the new proof and actual receipt for precise scope.

## Successor run: witness-core anchoring and verified TemplateMass

Read [AnchorCore.md](AnchorCore.md). The new argument bounds arbitrary correlated or edited rows that preserve a fixed surviving red/blue witness core. The exact mean inequality (26) and simultaneous tail bound rule out fixed relative amplification via typical old-pattern reuse at the k-limsup scale; (27) requires macroscopic new rows to differ in Omega(k) coordinates from every old row. The new finite AnchorCore draft is pending hosted verification. TemplateMass passed run 47360830777 with 28 total audits across five modules, and is promoted byte-for-byte (18 helper records). No parent solution, official acceptance or publication.

## Successor run: robust bounded-edit packing and verified AnchorCore

Read [NearRowPacking.md](NearRowPacking.md). All six modules in hosted run 47372740718 passed (33 audits); AnchorCore is promoted unchanged (19 verified helper records). The new mask bound (28) and weak-anchor bottleneck (29) handle bounded-edit rows that actually alter designated witnesses. The degree gate (31) is conditional on weak vertices. The NearRows finite draft awaits fresh hosted verification. Neither convergence nor the answer is established.

## Successor run: exact single-flip packing and verified NearRows

Read [SingleFlipPacking.md](SingleFlipPacking.md). All seven modules in run 47373695982 passed (37 audits); NearRows is promoted unchanged (20 verified helper records). The new restricted transversal gate is necessary and sufficient for single-flip pairs; exact one-sided group ILP (34) includes a fractional dual. The exhaustive Paley17 test checked 666451 anchors and all pair tests agreed. SingleFlip draft awaits verification. The parent remains open.

## Successor run: unconditional sparse-edit certificates

Read [SparseEditCertificate.md](SparseEditCertificate.md). The new witness-guided search at full C-v+2 extracts a bounded certificate (35) from maximum order. It eliminates the weak-anchor premise for typical separated-scale deletions, handles edit radius floor(k/(200 log2 k)), and permits deterministic h-sized deletions with exact near-row fiber rigidity. This is a written mathematical result; the abstract finite tree Lean draft awaits a fresh check. SingleFlip passed run 47374700752 with 39 audits (21 verified helper records). Parent limit and value remain unresolved.

## Successor run: predetermined far-row codebooks

Read [UniformCodebookObstruction.md](UniformCodebookObstruction.md). The written proof establishes (39): a single deletion can exclude a predetermined codebook of up to N/(2B) arbitrary centers and ensure exact deleted-anchor injectivity. At separated scales this codebook size exceeds h exponentially. The new uniform support-union lemma and repair of the positivity diagnostic are in the pending SparseEditCertificate draft. Run 47375768180 failed; its actual compiler report is archived, and two dependent audits contain sorryAx. No verified-helper count increase yet. Parent remains open.

## Successor run: verified bounded witness certificates and graph integration

Run 47393423337 passed all nine modules, including all five SparseEditCertificate audits (44 total); the source is promoted unchanged with SHA-256 `a02f78894158b096a2381091a4f558d0773c5194a1412255785d86a22ed7a5e9`. The new CodebookGraph draft instantiates the family certificate with the actual Ramsey threshold and produces a surviving monochromatic smaller-clique witness for every bounded edit of a fixed center, including a single h-deletion whenever the finite support budget leaves h vertices. This covers the graph part of the new written obstruction, but not the independent-set strengthening (39) or the asymptotic argument. Await its fresh hosted receipt. Parent remains open.

## Successor run: information cost of adaptive centers

Read [AdaptiveCodebookInformation.md](AdaptiveCodebookInformation.md). Even a randomized deletion-adaptive center must carry log2(N/(hB)) bits of mutual information with the deletion whenever it succeeds. For tuples, the disjoint certificate packing number gives the stronger bound (42), with a partial-success extension (43). The singleton certificate model attains the abstract bound, and total deletion entropy is too large to conclude convergence. A new graph-specific invariant relating jointly feasible far-row centers to certificate packing is required. This is written mathematics, not a new Lean verdict. Parent remains unresolved.

## Successor run: shared-support subcubes and graph check repair

Section 5 of [AdaptiveCodebookInformation.md](AdaptiveCodebookInformation.md) proves a single valid certificate can cover an entire subcube of dimension N-B, containing exponentially many mutually Omega(N)-separated centers far from all old rows. This refutes distance alone as a justification for disjoint-certificate packing, not a theorem about jointly feasible far rows. CodebookGraph's first run had all three allowed-axiom audits but failed warning-as-error on an unused Fintype parameter; the actual report is archived and the source scope repaired without suppressing any linter. Await the changed-source check. Parent remains open.

## Successor run: joint selected-witness Hall theorem

Read [JointWitnessHall.md](JointWitnessHall.md). Actual maximum order implies every choice of one deleted-old/new pair from each lifted forbidden monochromatic clique yields a matching saturating the new vertices. For any proposed near relation L, at least t-nu(L) distinct L-free mixed witnesses admit pair-disjoint selected endpoints. This requires jointly feasible rows and holds for every coloring of the restored interface; it is not a disjoint-full-support claim. The exact graph-specific CodebookGraph passed all three audits in run 47394684625 (52 total across eleven modules) and is promoted unchanged. The new JointWitnessHall draft awaits its own pinned check. Parent remains open.

## Successor run: trimmed L-free lift census

Sections 4–5 of [JointWitnessHall.md](JointWitnessHall.md) strengthen the selected-pair Hall result: L-free witnesses have transversal number at least t-nu(L) on the deleted-old and new endpoints, and hence a packing of pairwise disjoint restored-interface variable sets. The exact color-resolved independent-lift expectation (46) remains bounded below by t-nu(L)-|Z| after trimming any fixed endpoint set Z. The missing result is a conflicting upper bound on this genuinely joint census; the i=j=1 term needs new control. This is written mathematics. JointWitnessHall's pinned check is in progress. Parent remains open.

## Successor run: verified selected-witness Hall theorem

Run 47395346248 passed all twelve modules and 53 declaration audits. JointWitnessHall.lean is promoted unchanged, digest `92309afb3242c180051b3128fd89b4f11257653fdf888d2be7c03b36abade555`. There are now 24 verified helper records and no pending draft checks. The selected-pair-to-injection theorem uses the actual finite Ramsey threshold and pinned Mathlib Hall theorem; the L-free trimming and expectation arguments remain written mathematics. Next: find a conflicting upper bound for (46), particularly the i=j=1 term, or a genuinely different separated-scale argument. The exact parent remains IN_PROGRESS with two holes; no official parent verdict, answer or upstream PR.

## Successor run: iterated two-color interface core

Read [InterfaceCore.md](InterfaceCore.md). Compress the exact L-free lifted witness clauses to their crossing rectangles; iteratively remove pairs lacking one color and assign the opposite color at their first removal. All surviving L-free witnesses have their entire rectangle in the fixed core. The verified selected-witness Hall lemma gives nu(L union P*)=t, with robust trimming and mixed-pin degree constraints (49)-(51). Finite C5/Paley17 tests show strictly stronger elimination than a single round; exact test source and log preserved. The new InterfaceCore draft is not yet verified. All 24 previous helper records are unchanged. The hosted check is scoped to Support, JointWitnessHall and the new draft. Parent remains IN_PROGRESS with two holes.

The first scoped check [47404757053](https://github.com/tharunekam/math-work/actions/runs/47404757053) passed Support and JointWitnessHall, and five of six new declaration audits used only allowed axioms. InterfaceCore failed at the empty-finset base case of peelIter_fixed; that audit contains sorryAx. Replaced the unsuccessful simp with the previously elaborated subset/cardinality equality lemma. The new bytes need a fresh successful run. No new verified helper count yet.

## Successor run: balanced and lopsided core lift

Read [BalancedCoreLift.md](BalancedCoreLift.md). Balanced bipartite colors bound both endpoint counts by half the local core degree. Exact safe-color degree quotas reduce to an integral flow; sparse degree-two components give the trimmed singleton parity matching gate (56). Opposite-color rectangles intersect in at most one variable; the deduplicated long-clause lopsided criterion (58) implies an exceptional-pair matching bound. Finite parity tests (105 C5, 170 Paley17) validate the gate and show 17 strict reductions in each graph. All this is written mathematics. The corrected InterfaceCore draft's recheck is [47405312563](https://github.com/tharunekam/math-work/actions/runs/47405312563). Parent remains open.

## Successor run: verified recurrent interface core

Pinned run 47405312563 passed Support, JointWitnessHall and all six InterfaceCore declarations (11 total audits), no Lean warnings/errors and no unauthorized axioms. Promoted unchanged source SHA-256 `2e6d8779672e12a1eac504e6c5b74e2a60b6f1844e0009ce886aa135153bad89` with full receipt [HostedHelperCheck.run47405312563.json](HostedHelperCheck.run47405312563.json). There are now 25 verified helper records and no pending checks. The new degree/flow/parity/lopsided results in BalancedCoreLift.md are written mathematical arguments, not covered by this kernel receipt. Parent remains IN_PROGRESS with two holes, no official checker verdict or submission.

## Successor run: short-clause component elimination

Read [ShortCoreComponents.md](ShortCoreComponents.md). New written exact 2-SAT component gate (59) charges only unsatisfiable components after the long-clause exceptional relation, and (60) conditions independent long-rectangle probabilities on satisfiable short components. Finite test: 105 C5 and 514 Paley17 cases, with 5 and 50 strict improvements respectively, including Paley17 positive deficit. New ShortCore draft and scoped hosted check pending; no change to 25 verified helpers. Parent remains open.

The scoped pinned check [47414498016](https://github.com/tharunekam/math-work/actions/runs/47414498016) has actually started, exact head f60b0976d0eafae9e37121197e1072e33860ff8d. No clean verdict yet.

## Successor refinement: implication compression

Read [ImplicationClosure.md](ImplicationClosure.md). Simultaneous pin compatibility is exactly reachability condition (61); (62) drops impossible long rectangles, (63) compresses compatible rectangles to minimal SCC representatives, and (64) charges only a hitting set of these smaller supports while preserving the short satisfying assignment. The finite comparison is archived. These are written proofs, not part of the running Lean draft. No parent result.

## Successor run: verified short-core exception theorem

Pinned run 47414498016 passed all four modules with 17 declaration audits, including all six ShortCore audits. Promoted unchanged source SHA-256 eb6f1027055943dff9ec68ae34a5e392b2f4716cdc0c70bc250922f405125cb5 and archived [the actual compiler receipt](HostedHelperCheck.run47414498016.json). There are now 26 verified helper records. The SCC completeness, conditional long census and exact implication compression are written proofs beyond the kernel receipt. Parent remains IN_PROGRESS with two holes and no official verdict or submission.

## Successor run: localized SCC charge and compatible killer transversals

Read [KillerTransversal.md](KillerTransversal.md). Charge only self-complementary SCC variables rather than entire unsatisfiable short components; exact contradiction-path hitting test and compatible killer independent-transversal equivalence give the new gate (65), with greedy and m>=8D local-lemma certificates. The new KillerClosure draft is pending pinned verification; all 26 prior helper records are unchanged. No asymptotic bound or parent solution.

## Successor refinement: exact endpoint-cover optimization

Read [EndpointCoverObstruction.md](EndpointCoverObstruction.md). Equations (66)-(68) replace variable-level exception optimization with exact endpoint-cover/hypergraph transversal, and classify every short-optimal cover below t as a compatible long-transversal obstruction. The conditional disjoint contradiction packing uses actual binary rectangle geometry (r pairs have at most r+1 endpoints). Finite endpoint and stronger random synthetic checks archived. Neither parent obligation solved.

## Successor run: verified constructive compatible pin extension

Hosted check [47424398069](https://github.com/tharunekam/math-work/actions/runs/47424398069) attempt 1 failed before compiler due to HTTP403 fetching elan; attempt 2 completed successfully at the identical immutable head. All five modules and 25 audits passed, including 8 KillerClosure audits with no warnings/errors or disallowed axioms. Promoted unchanged source SHA-256 1fb9cb6284188f0aaad40ac553d8c2e1a170dc5122597caabebb6306fb981d79; [receipt](HostedHelperCheck.run47424398069.json). Now 27 verified helper modules. All 1,300 endpoint-cover samples had gamma_short=t (no surviving long groups at optimal covers), so this experiment does not validate graph-specific long conflict load. Prioritize structural short contradiction support estimates. The explicit independent answer and unconditional convergence are still missing; no official parent check or PR.

## Successor run: genuine short/full gap on noncopy replacements

Read [ShortDeficiency.md](ShortDeficiency.md). Equations (69)-(70) bound truncated endpoint charge via dual common-clique matching and deficient-row Hall deficit. Explicit noncopy Paley17 replacements give gamma_short<=10<11=gamma_full for the exact equal-row relation, with 2048 row paints verified. This refutes universal short sufficiency, not an asymptotic result; individually deficient rows are o(h) for typical separated deletions. New ShortDeficiency draft pending pinned verification, 27 prior helper records unchanged. Parent remains open with two holes.

## Successor refinement: exact singleton identity and strict binary amplification

Read [SingletonBinaryGap.md](SingletonBinaryGap.md). Truncation commutes with full peeling at the endpoint-feasibility level. Equation (72) sandwiches gamma_short between exact dual singleton matching and the one-smaller-clique matching. A second noncopy Paley17 replacement has gamma_1=6<gamma_short=9=gamma_full, with all 43758 cost-eight covers rejected (783 require binary contradictions). Both strict truncation gaps now occur on actual maximum-order replacements. The pinned check of ShortDeficiency is running at immutable head cc0d8503d046d194cabe18729a67c5557f9b4101, run 47435243746; no new kernel acceptance yet. Parent remains IN_PROGRESS.

Hosted run 47435243746 compiled all earlier dependencies; ShortDeficiency's three declaration audits reported only allowed axioms, but warning-as-error rejected the unused Nat.succ_eq_add_one simp argument. Removed exactly that argument and preserved the failed receipt; fresh verification required.

## Successor run: verified ShortDeficiency

Run 47435696347 passed all five modules (20 audits, 3 new). ShortDeficiency is promoted unchanged (28 verified helper records). Parent remains open. Proceed to mixed-core union occupancy and local short obstruction packing.

## Successor run: mixed-core union overloads and exact short-cost separation

Read [MixedCoreCapacity.md](MixedCoreCapacity.md). New written (74)-(75) give local residual mixed-core Ramsey capacities on the UNION of the old/new endpoint groups and multicover demands. Exact noncopy tests: B capacity cost=short cost=9; A capacity cost=9<short cost=10<full cost=11. All 32 minimum A capacity covers have bounded unit-propagation contradictions. New MixedCoreCapacity draft awaits its own pinned check. Parent remains unsolved.

## Successor run: alternating defect cycles

Read [AlternatingDefectCycles.md](AlternatingDefectCycles.md). Exact short satisfiability is equivalent to noncontradictory binary closure of original singleton literals and simple odd alternating defect-cycle seeds. Nonstar cycles have fewer endpoint supports. Pure-binary minimal support is at least five, sharp on four residual covers in Example A; all have two triangle-defect forces joined by a binary clause. Parent remains open; MixedCoreCapacity check is pending.

## Successor run: verified union capacity and forest gluing upper gate

Pinned run 47445101852 passed MixedCoreCapacity (29 verified helper records), archived unchanged. Read [ForestShort.md](ForestShort.md) for exact forest-star messages, flexible local gluing, and the upper bound gamma_short(L)<=|Z|+|B|+|F| (77), bad-star/feedback cost. New ForestShort draft pending. No parent proof.

## Successor run: exact forest endpoint deletion

Read [ForestEndpointDP.md](ForestEndpointDP.md). Four-state rooted tree DP computes exact minimum extra endpoint-deletion cost on a short forest core, giving feedback correction (78). 5000 actual noncopy Paley17 residual tests; every forest DP matched exhaustive endpoint optimization and unpeeled SCC at cost zero. Parent remains open; ForestShort draft awaits its pinned receipt.

Hosted run 47446068828 passed all seven modules (28 declaration audits, three new) with zero Lean warnings/errors and only approved axioms. ForestShort promoted unchanged; 30 verified helper records. The forest iteration and minimum-deletion DP (78) remain written proofs, not kernel-certified. Continue with graph-specific feedback/forced-star cost bounds at separated Ramsey scales. Parent remains IN_PROGRESS with two holes.

## Successor run: bipartite binary clause graph and directed separators

Read [BipartiteShort.md](BipartiteShort.md). New exact written gate (79) on a bipartite binary clause graph: phase change turns all binary prohibitions into monotone implications, and the minimum endpoint cost is the minimum matching number of a positive-to-negative directed vertex separator. Node-splitting max-flow gives (80), and a variable odd-cycle transversal plus separator gives (81) for arbitrary cores. This avoids charging endpoint feedback vertices wholesale. New Lean draft pending its pinned check, 30 previous helper records unchanged. Neither parent obligation resolved.

Pinned check [47451652095](https://github.com/tharunekam/math-work/actions/runs/47451652095) passed all eight modules with 34 audits (six new), no warnings/errors and only allowed axioms. BipartiteShort is promoted byte-for-byte with SHA-256 fdda1a58fc77effd3da8bdcd04ae879bae8ea0fe7a8b44b22452c3b7ca9aaf65 (31 verified helper records). The 1,500 actual noncopy residual checks all passed, with 296 bipartite binary graphs (59 on cyclic endpoint graphs) and 293/296 minimum-cardinality separator endpoint-cover bounds exact. The matching cost strictly improved separator cardinality in 10 cases. Graph-level separator matching is written mathematics. Parent remains open.

## Successor refinement: full rectangle Horn phase and seed matching

Read [HornClosure.md](HornClosure.md). Pair-expanded 2-SAT criterion (83) is exactly renamability to Horn, including nonincident variable pairs from long clauses. The complement paint eliminates all nonsingletons for a valid phase; hence the actual maximum-order full obstruction forces the positive singleton matching lower bound (84), and arbitrary phases yield the joint charge (85). In the Horn case bounded-width depth gives the full-clause shallow-packing/deep-derivation dichotomy (86). New HornClosure draft pending pinned check. Parent remains open.

## Successor: verified HornClosure

Pinned check 47452347284 passed all nine modules (41 declaration audits, seven new), zero Lean warnings/errors, approved axioms only. Promoted exact verified source with SHA-256 `ef69665321921b3318ec52c5e6e521b550dd4e84886cdf0f92173498cd012308`. Checked dependency hashes match previous records. See [receipt](HostedHelperCheck.run47452347284.json). There are now 32 verified helpers. The full parent remains open with two holes.

## Successor: one-color-conditioned full witness census

Read [OneColorSelection.md](OneColorSelection.md). Exact product (87) follows from opposite-color rectangle linearity under independent one-per-red choices. All red rectangles are deterministically killed. Capped endpoint charge (88) uses exact violation probabilities; minimal red transversals give private witness fans (89). The new Lean draft awaits pinned verification; no parent result.

The noncopy experiment passed 1500 exact residual-cost checks, 2703 exhaustive orientation probability checks (513227 enumerated selections); capped bound improved fair paint in 517 cases, uncapped one-color count in 439, core matching in 364, and equaled optimum in 1306. [Further optimization](OneColorOptimization.md) proves exact minimal-clause reduction, prize-collecting capped-selector identity (90), and convex cap feasibility / water-filling separation certificate (91)-(92). These are written results. Pinned check [47465014045](https://github.com/tharunekam/math-work/actions/runs/47465014045) launched at immutable draft head df138203914ba252bfd40fe42bef56377fae9275; no verdict yet. Parent remains open.

## Successor: verified one-color selection kernel

Pinned run 47465014045 passed all ten modules (45 audits, four new), zero Lean warnings/errors, approved axioms only. Promoted exact verified source with SHA-256 `b028840c6235b8869839e900861934fa3bf748eb3d1163dcb55400c4998aa7db`. Checked dependency hashes match previous records. See [receipt](HostedHelperCheck.run47465014045.json). There are now 33 verified helpers. The probability product and optimization remain written results, not kernel-certified. The parent remains open with two holes.

## Successor: shared priority selection

Read [PrioritySelection.md](PrioritySelection.md). Reused per-pair priorities give exact conditional product (93), graph-specific read-load Holder bound (94), moment and common-competitor caps (95), strict cap separation from all independent clause laws, and exact local order DP (96). Restricted long-long separated-scale estimate is proved, not full thin/short obstruction control. New PrioritySelection draft pending pinned check; 33 verified helpers unchanged. Parent remains open.

Exact finite priority experiment: {"cases":1000,"nonempty":476,"blueEvents":2472,"bruteOrderChecks":2463,"bruteOrders":191316,"dpStates":27976,"strictProbabilityImprovements":372,"strictProbabilityWorsenings":22,"priorityBetterCapped":5,"priorityWorseCapped":2,"priorityBetterInteger":1,"priorityWorseInteger":0,"priorityExact":993,"independentExact":992,"readBoundChecks":2472}. All probability DPs, small brute order checks, read-load bounds and exact endpoint-optimum checks passed. See priority_selection_test.js and .json. Compare only against independent *uniform* selection with the same exact capped endpoint optimization; neither dominates in general. These are finite noncopy Paley17 tests, not an asymptotic theorem.

## Successor: verified shared-priority selection kernel

Pinned run [47471324581](https://github.com/tharunekam/math-work/actions/runs/47471324581) passed all eleven modules and 48 declaration audits (three new), no Lean warnings/errors and approved axioms only. All ten prior dependency hashes match their recorded digests. Promoted exact verified bytes SHA-256 b497f75563731fae55ec2f4f52d85b3cb90a9b2b1d2e14c7fcdd4c4ce03da7ad, [receipt](HostedHelperCheck.run47471324581.json). There are now 34 verified helpers. The conditional probability, graph read-load, moment and separated-scale bounds remain written mathematics, not covered by this receipt. Parent still IN_PROGRESS with two holes.

## Successor: conditioned Bernoulli one-color law

Read [ConditionedSelection.md](ConditionedSelection.md). Exact formula (97) and Harris product cap (98) apply to all full opposite-linear blue rectangles without a read-load exponent. Thin competitor transversal certificate (99) is conditional, not a graph-specific asymptotic result. {"cases":1000,"nonempty":476,"weightedAssignmentVisits":417276,"exactFactorizationChecks":7416,"productCapChecks":7416,"conditionalBetterThanBothCapped":14,"conditionalWorseThanBothCapped":23,"conditionalBetterThanBothInteger":0,"conditionalExact":992,"productCapExact":991,"priorityExact":993,"independentExact":992}. Finite tests archived. Parent remains IN_PROGRESS with two holes.

ConditionedSelection draft proves the exact deterministic event split and attempts a complete finite weighted-Bernoulli Harris induction with seven declaration audits. Its hosted pinned development verification is requested by the workflow change; no compiler verdict yet. 34 previously verified modules remain unchanged.

## Successor refinement: block caps and strict competitor exchange

Read [ExchangeCompression.md](ExchangeCompression.md). Block caps (100) exploit common competitors; weighted minimum red hitting sets exclude every strictly compressible blue rectangle (101). Actual maximum order forces endpoint transversal gate (102); thin shared row/column competitor condition (103) is explicit but not established at separated scales. {"cases":1000,"nonempty":476,"orientations":2000,"blueEvents":2472,"strictlyCompressible":22,"noncompressibleNotTight":424,"minimumRedHittingSets":2579,"outsideTransversalVisits":417552,"uniformExchangeExact":956,"uniformTightExact":973,"exchangeBetterThanBothCapped":2,"exchangeBetterThanBothInteger":0,"tightBetterThanExchange":17}. ConditionedSelection pinned check [47476645516](https://github.com/tharunekam/math-work/actions/runs/47476645516) running at exact draft head 2429ab38859d27263dbb44bc6d774efeca519958. No new compiler verdict. Both parent holes remain.

Hosted run 47476645516 compiled all 11 frozen dependencies. Five new audits were clean; mix_covariance and average_harris failed due to unknown ring tactic (sorryAx in failed elaboration). Archived the actual receipt; added explicit Mathlib.Tactic.Ring import without changing the proof, and added the strict cardinal exchange kernel (two more audits). New immutable source requires its own check; 34 verified helpers unchanged.

## Successor refinement: exact weighted exchange and balanced dual certificates

Read [WeightedExchangeDual.md](WeightedExchangeDual.md). Optimizing positive weights and endpoint covers of incompressible clauses is EXACTLY original endpoint feasibility (104), even with two-level integer weights. The strict theorem of alternatives (105) identifies nonnegative balanced exchange certificates obstructing any prescribed choice of local exchanges. {"cases":1000,"nonempty":476,"weightProfiles":12000,"weightedExactExchange":990,"weightedExactTight":995,"uniformExactExchange":956,"uniformExactTight":973,"weightedStrictImprovementExchange":35,"weightedStrictImprovementTight":22,"weightedBeatBothPriorInteger":6,"twoLevelExactChecks":2000,"minimumWeightAssignments":13776}. Structured profiles are distinct from the oracle optimal paint used to check the identity. Repaired pinned draft [47477010431](https://github.com/tharunekam/math-work/actions/runs/47477010431) is running. Parent remains open.

## Successor: verified finite Harris and cardinal exchange kernel

Pinned check [47477010431](https://github.com/tharunekam/math-work/actions/runs/47477010431) passed all 12 modules, 57 declaration audits (nine new), no Lean warnings/errors, only approved axioms. All 11 prior dependency hashes match their recorded digests. Promoted exact checked bytes SHA-256 0c59179f18c10267118ef60014ea00e75529b4499f6bc403817da99fcfcb003b, Git blob a74f62d0bd4f87db6e5c6f370c93c2cced3715ea; [receipt](HostedHelperCheck.run47477010431.json). 35 verified helpers. Three test scripts fetched at immutable commits and rerun against archived JSON, exact readback match. Weighted and block-cap results are written mathematical arguments outside the new kernel proof. Both parent holes remain, no official checker or PR.
