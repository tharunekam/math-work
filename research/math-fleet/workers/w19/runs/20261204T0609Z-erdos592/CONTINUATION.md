# Erdős 592 — w19 continuation

The exact whole target remains **IN_PROGRESS and unsolved**. No official root check, proof submission, upstream merge, or prize award is claimed. The research target skeleton has two explicit placeholders. Completed helpers and finite-model experiments are separately identified below.

## Ownership and entry points

Read the newest worker STATE.json and CLAIM.json on `research/math-fleet/w19`, then fresh operations and legacy registries. Foreground run `w19-20261204-0607` holds generation 1 of `lefttosolve:Erdos592.erdos_592`; its live expiry must be read from the registry. Never adopt this run identity while it remains active. Preserve other workers and use fresh compare-and-swap updates. Read the current fleet guide before resuming.

## Exact objective

For every countable ordinal β, classify `OrdinalCardinalRamsey (ω ^ β) (ω ^ β) 3` with a genuine explicit answer. The unresolved family is β = ω^γ where γ has exactly three indecomposable terms in expanded Cantor normal form, including mixed terms. Proving only γ = 3 does not finish the target. Known-region verdicts also need actual formal proofs or accepted prerequisites; conditional reduction arguments do not discharge them.

## Durable proved and checked results

1. `lean/W19TurnScheduling.lean` proves the synchronous, three-unfinished-pair turn invariants, exactly two cyclic deadlocks and safe cut conditions. Its source and seven-declaration axiom audit passed native Lean 4.33.1, using no axioms. Receipts are under `verification/`. Commit `d859589ebb72b39d3dcef5d23ac12f7f95705ae3` preserves those bytes. No full game simulation is claimed.
2. `finite-model/MILESTONE.md` describes a common-first-profile, pair-specific-second-profile height-three obstruction. The minified certificate is successor-closed, has 1240 states and 1612 checked transitions, and excludes all terminal states. Python checks include every permitted gap height; they do not rely on the greedy search optimization. The parent and an independent reviewer reran the certificate. This refutes a proposed sufficient condition for synchronous scheduling, not the uniform-static conjecture or the ordinal Ramsey relation. Exact hashes and fresh receipt are in the finite-model directory.
3. `MANUSCRIPT_AUDIT.md`, `SOURCE_FINDINGS.md` and `MODEL_REVIEW.md` record source-grounded scope checks and the missing shared-tree compatibility inference. The newly posted first-three-summand manuscript cannot currently supply a proved Lean input. Do not redistribute its unlicensed full source from scratch.

## Additional verified helper interfaces

`W19OrdinalCoreNarrow`, `W19BoundedPivot`, and `W19NestedPivot` passed native Lean compilation with empty output and zero exit status. Their 18 audited declarations depend only on the standard approved axioms propext, Classical.choice, and Quot.sound. Exact source hashes and independent review are in `verification/partial-milestone-summary.json` and `BOUNDED_HELPER_REVIEW.md`. These establish the canonical graph interface, bounded nested pivot data and its exact in-range interpretation; they do not establish the missing joint strategy realization. The older broad-import Core draft is superseded by the checked narrow module.

## Verified ordinal frontier and general scheduling constraints

`W19OrdinalFrontier` now has a clean native build and 24 standard-axiom audit reports. It proves the five ordinal shape classes are exhaustive/exclusive, the least three-term exponent shape, and countability transport. Its Ramsey classification assembly still takes all literature verdicts and the three-term verdict as explicit hypotheses; those hypotheses are not discharged.

`W19ClockTraps` now proves for arbitrary schedule lengths that an early final AB cut traps the state before AC completes, plus the initial AC-only deadlock. `W19HeightConstraints` proves an exact realization criterion for arbitrary indexed families of finite gap sets: each required maximum must have a point whose height is no greater than the required height of every other set containing that point. With all targets in [1,K], every physical gap can be chosen in [1,K]. The no-lower-cover equivalence isolates the height obstruction for a fixed chronology; it does not choose a chronology or prove adaptive joint realization. Seven and nine axiom reports respectively use only approved standard axioms.

`finite-model/GLUING.md` contains independently reviewed, length-independent ordinary proofs of endpoint nesting, a flat-auxiliary adapter and a top-separator composition rule. Root reran all 340 adapter and 16 separator constructor checks. These constructive gluing proofs have not yet been formalized as full Lean game simulations. `INTERVALS.md` connects max constraints to nested-span inversions and records calibration limitations.

## Verified finite prediction, three-summand semantics and gap geometry

Five further modules have clean native Lean builds and 56 audited declarations, with only the approved standard axioms. Their exact source hashes, compiler commands, stdout, exit statuses, and axiom reports are under `verification/`; `verification/semantic-geometry-milestone.json` indexes this checkpoint.

- `W19LookaheadLimits` proves that every bounded prefix of nested pivot data can agree while the next boundary height is 1, 2, or 3. This is a limitation of that particular observation, not of finite-color prediction on full terminal histories.
- `W19GamePrediction` ports the minimal accepted Erdős 591 game foundation with attribution and proves finite table prediction, later history-dependent selection of table entries, and pointwise preservation of indexed already-winning residuals. It does not force different table entries equal, give a uniform threshold for an infinite family, or produce simultaneous plays.
- `W19ThreeSummands` proves the exact semantic bridge: the expanded CNF term count is three precisely when the ordinal is `ω^a + ω^b + ω^c` for `c ≤ b ≤ a`. It also transports countability to these exponents. No Ramsey verdict is assumed to follow merely from the shape calculation.
- `W19GapTree` constructs nested convex partitions from an arbitrary positive bounded gap word and proves that interval maxima give the exact level at which ordered endpoints meet. Level zero separates leaves; the maximum level joins every leaf. `GAPTREE_REVIEW.md` records an independent review.
- `W19GapTreeRealization` connects the previously verified lower-cover criterion to exact interval maxima and these nested partitions. It realizes fixed interval prescriptions; it does not choose a legal chronological interleaving or supply adaptive tree headers.

The checked sources under `lean/` supersede earlier development copies of these modules under `drafts/`. Drafts are not accepted proof evidence. The separate broad-import `W19OrdinalCore` draft remains superseded by `W19OrdinalCoreNarrow`.

`finite-model/NESTING.md` and its constructor script reconstruct the S, U, Middle-Nest and dual families as ordinary all-length proofs. Their necessary rejection disjunctions imply a four-strict-height obstruction under explicit endpoint inequalities. The unrestricted four-height obstruction theorem remains unproved. Every small constructed certificate was independently checked; enumeration is not used to infer the arbitrary-length conclusion.

## Active development, not yet counted as proved

`W19SmallRamsey` now verifies the exact positive cases β = 0 and β = 1, using a direct triangle-free graph argument. Its native source build is clean and its seven audited declarations use only permitted standard axioms. Exact sources and receipts are under `lean/` and `verification/`. The accepted upstream Erdős 590 `variants.two` port for β = 2 remains in the fresh compiler queue.

The full attributed source ports `W19Specker` and `W19SpeckerNegative` remain preserved under `drafts/`, with manifests and immutable source provenance. Their fresh checks are pending. The negative port covers natural exponents n ≥ 3 only. `KNOWN_REGION_AUDIT.md` records the exact distinctions between these accepted finite cases and the missing countable-region interfaces. A root-owned `W19PinningTransfer` draft supplies the intended graph pullback interface; its initial elaboration failures concerned only explicit set-image rewriting, and its corrected build/audit is running.

Actual Lean proof drafts now implement the pinning square construction, successor lifting, and a countable limit construction: `W19PinningSquare`, `W19PinningSuccessor`, and `W19PinningLimit`. These have no intended assumed literature theorem, but their fresh compiler checks are pending. The square map uses a cofinal interval partition and injective enumeration into natural-number blocks. The successor step uses infinitely many full-type fibers. The limit step discards finite fibers, pins the remaining full-type index set, and maps each block injectively into an omega block. `PINNING_CONSTRUCTION_PLAN.md` spells out the arguments and exact remaining obligations. The final ClassB arithmetic reduction and all fresh checks remain required.

The additional drafts `W19DecomposableLimit` and `W19ClassBNegative` now implement that last-CNF-term reduction and the full ClassB assembly. This is a complete intended proof chain with no intentional holes, but it remains unverified and may require compiler repairs. Do not replace the ClassB hypothesis in any claimed checked result until every dependency and the final assembly have clean native and axiom-audit receipts.

`W19PrincipalPartition` ports the accepted Erdős 591 vertex-coloring argument to every ordinal universe and proves that removing a smaller suborder from an omega-power leaves its full type. Its source compiled cleanly at 07:40:35 UTC and its two-declaration standard-axiom audit passed at 07:42:05 UTC. This is an ordinal indivisibility lemma, not an edge-coloring classification.

Two agents are attacking the uniform height-three chronology problem: one handles flat auxiliary profiles at arbitrary lengths; the other handles general profiles and normal-form or finite-feature obstructions. These mathematical obligations remain open. Prefer narrow canonical imports for helper development, read-only caches, private outputs, the shared runtime lock, and streaming logs. The unchanged official checker is required for a completed root candidate.

Further frozen finite-model results are in `flat-y/` and `finite-model/GENERAL_Y_TAIL.md`. The finish-aware S extension proves ordinary all-length compatibility for every constant-Y profile whose X word uses at most two heights. The U(last maximum) construction also gives a stronger completion property whenever Y's constant height is at most every X height. Exact restricted closure certificates refute the unrestricted no-early-C normal form. The general-Y extension identifies five explicit interval inequalities sufficient for a retained finish handoff; it does not assert that all profiles satisfy them. The `frontier` symlink points to `finite-model` so relative imports in the preserved flat-Y scripts remain valid.

The stronger finite-model milestone is now complete in ordinary mathematics: `flat-y/FLAT_THREE.md` proves compatibility for every finite common X word over {1,2,3} and every constant Y height in {1,2,3}, at arbitrary length. An explicit five-phase formula handles the cases left by the nesting families; the proof retains C's necessary early finish. `FLAT_ONE.md`, the direct finish-prefix dual, constructor scripts and hash-bound receipts make the argument reproducible. Root and frontier reviewers checked the height-one and generalized phase arguments. The integrated constructor uses no target schedule search. This theorem is not yet a Lean event-model proof, and it does not cover arbitrary nonconstant Y, adaptive game histories, or the full ordinal target.

`finite-model/COHERENT_FLAT_ONE.md` extends the constant-one case to different X words and different pair lengths, provided their explicitly defined finite signatures agree. The signature records global and endpoint heights, the prefix/suffix maxima around the first/last global maximum, and whether that maximum occurs more than once. Its range is finite independently of word length. The explicit unequal-clock constructor was independently checked on unequal-length examples, including cases where the cross-profile selected indices have the opposite numerical order. This is a theorem about completed static profiles; it supplies neither online selector agreement nor a fixed point of adaptive strategy responses. `FLAT_PROFILE_REVIEW.md` reviews the earlier common-profile theorem separately.

`finite-model/FINITE_FEATURES.md` preserves the stronger equal-global-feature obstruction and the narrow 4,164-case positive signature probe, including the latter's scope and recorded execution provenance. These experiments guide a structural proof; they are not substitutes for one.

## Current mathematical route

The accepted Erdős 591 proof, credited upstream to @aliuyar1234, supplies Script/Weave and a finite-history prediction theorem. A fixed cut in a nested profile has bounded ancestor indices and prefix counts, even when the full profile is unbounded. That gives useful finite observations but does not alone fix the next LCA height.

The finite-history theorem can predict any finite-valued statistic of a full terminal history, even when cut indices or internal lookahead are unbounded. The actual commitment question is whether the relevant shared cuts are definable from that one residual history, or from a precommitted finite family of external selectors. For finite E and C, applying prediction to the entire table E → C freezes all possible external choices simultaneously; it does not force different table entries to be equal. A synchronization proof must derive the needed equality of closing heights and causally legal shared histories.

The finite-model agent is deriving a gluing relation retaining matched pair cursors, turn/completion state and all pending interval maxima/closing heights. Finite local boundary data alone do not bound cursor skew or show that all slices arise coherently from one uniform adaptive strategy. Matching global profile maxima is insufficient: existing asymmetric rejected profiles include equal maxima and equal endpoints across all three pair games. Internal critical spans still matter. A proposed finite signature must survive explicit counterexample checks and receive a genuine arbitrary-length proof. Do not repeat broad bounded enumeration without a concrete new structural target.

## Verified pinning transfer and explicit event semantics

`W19PinningTransfer` now has a clean native source build and nine standard-axiom audits. It proves arbitrary graph pullback preserves finite clique freeness, that images of independent source sets remain independent, and that a genuine pinning map transfers a negative canonical partition result. No injectivity or order preservation of the pinning map is assumed. The earlier elaboration attempts are preserved; the checked copy under `lean/` supersedes every draft and the provisional status above.

`W19EventModel` now has a clean native source build and ten allowed-axiom audits. It defines one common physical event word, completion-sensitive clock legality, owner traces, all-and-only mask-selected leaves, and exact interval maxima. Its canonical mark enumeration is determined by the real mask bits, including different pair lengths. It proves a complete legal word yields an actual clock path and inherits the finish-order invariant. `W19CertificateSoundness` is being checked as the link to simultaneous canonical hierarchies. `W19AlignedRounds` is a draft explicit variable-height constructor for the aligned family X=Y followed by one final gap. Neither draft is treated as a checked certificate in this snapshot.

The ordinary finite-signature theorem now covers every constant second height h in {1,2,3}, different first words, and arbitrarily different lengths in the three pair games, provided their six-component first-word signatures agree. There are at most 126 combined (h, signature) values. `finite-model/COHERENT_FLAT_THREE.md` and its constructor/receipt provide the exact statement, and `flat-y/COHERENT_FLAT_THREE_REVIEW.md` independently checks its scope. The positive result is for completed static profiles; it does not choose a move before adaptive headers are known. The actual-game task is to synchronize the two right openings, verify which marked children are mandatory, and identify the A/B headers already fixed when both C quotas become known. Nonconstant Y and the transfinite three-summand family remain open.

`INITIAL_RANGE_SOURCES.md` records exact accepted sources for β=ω and β=ω². Complete source-port drafts `W19ChangPositive` and `W19SchipperusTwoPositive` retain the original proof bodies, replace only target imports and exported theorem names, and use the canonical predicate. `W19InitialRange` combines those cases with the checked small cases and the intended ClassB negative result to state the precise interval below β=ω³. These three modules are unverified in this checkpoint. The whole root skeleton still has two placeholders; no official acceptance, PR, merge or prize is claimed.

## Finite exponents, transfinite pinning and actual-game headers

The native proofs W19Specker and W19SpeckerNegative now establish the exact classification on all natural exponents: 0, 1 and 2 are positive; all n ≥ 3 are negative. W19PinningSquare proves that each countable principal ordinal above ω pins ω²; W19DecomposableLimit extracts a suitable countable additive decomposition for each countable nonprincipal limit exponent. The transfinite successor proof has a clean source build; see its later full audit before treating it as completed. The nonprincipal limit pinning construction and the complete hB assembly remain separate checks.

W19CertificateSoundness proves that one clock-legal event certificate yields the six required gap profiles on actual shared owner trees. W19AlignedRounds supplies an explicit complete clock path with owner traces for X = Y followed by one gap, for arbitrary variable-height Y; W19AlignedGeometry is its distinct geometry build. W19PredictedHeader, independently kernel checked, makes two finite-range predictions and plays one exact-quota common header in the actual game semantics. Its code, audit and recipe live in finite-model/. The ordinary hard-case causal header comparison does not give arbitrary three-level Script playback, winning strategy extraction or the root classification. The unchanged official checker is reserved for a complete exact root proof.

## Transfinite pinning maps, six exact physical profiles, actual Script transfers

W19PinningSuccessor explicitly pins ω^(δ+1) to ω³ for countable δ ≥ 2. W19PinningLimit pins ω^(ρ+σ) to ω³ for countable ρ ≥ σ ≥ ω. Each gives a negative result by the verified graph pullback and the finite Specker obstruction. These results and W19DecomposableLimit supply the branches for the final, separately checked Class B assembly (pending at this checkpoint).

W19AlignedGeometry proves all six interval maxima on the same owner trees for X=Y++[t] and arbitrary bounded positive Y. W19NestFirstGeometry proves the general interval-maximum law for concatenated finite gap lists, including the seam. In finite-model/, W19PlainFinish, W19FinishTransfer and W19CursorTransfer certify actual game finish and endpoint-objective transfer; W19ScriptHeader identifies the clocked header with both orientations of the 591 Script node. They require the indicated shared residuals/headers; they do not construct a universal winning height-three play.

For the published four-level 21-run pattern, the finite search distinguishes two translations. With prescribed maximum of every run, the entire closure has 1,780 states and 5,476 labeled transitions; the accepting triple is absent. Requiring only the final point in each interior run admits a concrete 36-letter triple. The Python recipe contains both and checks positive witnesses by direct projection. W19PatternAutomaton and W19FourRunCertificate are explicit independent Lean verification drafts. Neither model alone proves the pattern unavoidable in a full ordinal copy.

## Class B is proved for all countable exponents

W19ClassBNegative.countable_ClassB_pins_cube and countable_ClassB_negative are now kernel verified and independently audited. For EVERY countable β ≥ 3 that is not additively principal, a pinning map from ω^β to ω³ gives the negative answer for the exact canonical predicate. There is no literature hypothesis or surjectivity assumption. Class A was verified previously. This discharges two classes in the five-way ordinal partition; the remaining classes include the open three-summand family, and class counts do not measure progress on the root proof.

W19MarkedCuts certifies that each required marked-positive child in a genuine 591 Reads completion contributes a cut, while a wholly unselected subtree is plain. W19NestFirstClocks verifies the three arbitrary-length clock phases for a nested family. W19PatternAutomaton checks finite transition invariants in general. The large four-level certificate's first combined-array reduction was killed with exit -9; the generic theorem passed, but the specific certificate is still a draft. A targeted static run-maximum search on all 1,662 height-three patterns within two interior edits of the three adjacent-level collapses of the four-level pattern found a triangle in each. No generality beyond this stated neighborhood is inferred.

FREEDOM_LEMMA_REVIEW.md gives two ordinary counterexamples to an auxiliary unrestricted freedom assertion in the archived prepublication TeX. The fixed-length family has lexicographic type α² for α=ω^ω, even though each two-letter fiber has type strictly below α. This isolates an obstacle to using that archived extraction step as written. It is not a counterexample to the published partition theorem or an ordinal classification.

## Shared mark maps, exact endpoint controls and the unbounded mixed target

W19SmallEventCertificate supplies an explicit small joint certificate; W19NestFirstMarks verifies the reusable first-host, prefix and suffix mark embeddings for arbitrary word lengths. The longer S(0) construction has code for the indices, layouts, traces, physical word and six-profile assembly, staged here as drafts until each fresh source and audit pass. NEST_FIRST_HEADERS.md gives its scoped ordinary local header argument, conditional on knowing the first-gap/max height. W19ControlShape checks that the actual one-endpoint Architect transcript records the positive child skeleton, and that unmarked fillers contribute no such controls.

W19TransfiniteLayers preserves the mixed lengths in a concrete target: layer(x,t)=x^(ω^t); layer(x,r+s)=layer(layer(x,r),s). Applied at the three ordinal iteration lengths ω^a,ω^b,ω^c, not just three successive single steps, this gives the exact α of each open instance. Its two directions are a reformulation, not a proof of any verdict. W19RunSemantics further relates points in the height-run calculation to the projection transition. The two modules and specific four-level invariant remain unverified at this snapshot.

A new strategy-level obstruction is under investigation: a later marked-child count can depend on the as-yet-unseen value of the first Y leaf, despite a fixed first root quota. Check the resulting actual pair-game witness, the strength of its payoff, and whether any obstruction applies to canonical triangle-free ordinal graph payoffs. An arbitrary history payoff alone does not decide Erdős 592.

## Kernel-checked four-level obstruction and why flatness needs a graph hypothesis

The specific four-level invariant has passed the pinned native checker: W19FourRunCertificate.checked and no_accepting_stream use only propext and Quot.sound; the initial state uses no axioms. The checked finite invariant excludes the shared accepting state for words of any finite length. W19RunSemantics separately proves the point transitions for a first, continuing and next run with a prescribed maximum. This establishes the finite obstruction, not its unavoidability in every full ordinal copy. The successful blockwise certificate supersedes the failed single-array reduction. W19NestFirstIndexed, W19NestFirstLayouts and W19NestFirstTrace verify the arbitrary-length incidence masks, physical layouts and owner projections of the nested S(0) family. Assembly with clocks is a separate final step.

NONFLAT_WINNING_GAME.md and NESTED_INTERVAL_COMPLETION.md give an ordinary graph/strategy separation: the first Y leaf controls a later quota even at fixed opening size, with unbounded nonflat defects and fixed first-word signature. The physical transcript decoder, full-play extraction and causal realization are not yet all kernel checked. Adding all nonnested interval pairs preserves nested inside payoffs and destroys infinite independent sets but produces triangles; consequently this does not exhibit a triangle-free countergraph to the canonical ordinal statement. W19IntervalEnvelope is the separate generic graph theorem in progress.

The freedom note now also gives a prefix-free family of strictly increasing natural words ordered like the dyadic midpoints. Every countable ordinal embeds, but every prefix has at most three immediate next symbols. Thus a total-order-type threshold alone cannot repair the archived unrestricted freedom lemma. Extra structure of actual tree images matters. W19FreedomCounterexample addresses the independent fixed-length bounded-fiber objection, not the partition verdict.

## Complete arbitrary-length first-host certificate and transfinite reduction

The eight native S(0) module/audit pairs are now verified (40 audited declarations; exact manifest flat-y/NEST_FIRST_VERIFIED.json). W19NestFirst.certificate and .sound give a single turn-legal event word and all six exact interval maxima on its three physical trees for independent AB, AC and BC lengths and arbitrary bounded positive profiles, under the one condition X_AB[0]=max(X_AC). This is an arbitrary-length construction, not a finite enumeration. It is still a static certificate, not a theorem about every adaptive winning strategy. The separate inequality version splits the terminal cut to allow X_AB[0]≥max(X_AC); it is under verification.

W19TransfiniteLayers.all_three_iff now gives a checked, noncircular reformulation of the entire positive three-summand question in three transfinite iteration lengths; normality of the ordinal layer does not imply a Ramsey limit rule. W19IntervalEnvelope proves that adding all nonnested interval pairs preserves payoffs on strictly nested intervals, makes every independent set finite, and necessarily destroys triangle-freeness on an infinite carrier. W19ShapeCodec parses the marked skeleton from the actual one-endpoint control numbers. NONFLAT_POLICY_TRIANGLE.md gives an explicitly parameterized ordinary triangle for the particular nonflat policy, leaving the generic graph problem open.

W19FreedomCounterexample gives a checked fixed-length ordinal-sum witness of total type (ω^ω)² with a monotone key of index type ω^ω and every fiber strictly smaller. Eleven declarations passed the permitted-axiom audit. It isolates an obstacle to the archived generalized extraction argument, not a failure of the published partition theorem. The proposed repair BOUNDED_FREEDOM_PLAN.md uses branching of proper type β<α and a different argument; its applicability to natural-leaf patterns still needs proof.

W19NeighborhoodPruning and W19NeighborhoodFusion are drafts of a complementary necessary property of a true countergraph: in every full suborder of a countable principal limit type, find another full copy on which each ambient vertex's neighborhood is order-bounded. The threshold is allowed to depend on the vertex. Uniform boundedness, which would trivialize a crucial step, is not asserted.

## Graph constraints on full copies; nonflat quotas need not be jointly disclosed

W19NeighborhoodPruning proves that for a triangle-free graph with no independent suborder of the whole principal order type, every finite list of prescribed neighborhoods can be removed from every full suborder without decreasing its type. It also checks the exact membership description after deletion and the version above a small bounded prefix. The fusion draft diagonalizes this over a countable vertex enumeration. W19UniformRanks uses the accepted 591 countable transversal proof with arbitrary universes to pursue the complementary statement: neighborhood ranks on a double omega power cannot all stay below a uniform proper bound. W19CountergraphNormalForm combines these two statements, conditionally on the concrete builds. All three are drafts at this checkpoint; no contradiction or full partition result is asserted.

W19PhysicalTrace proves that the actual one-endpoint script can separate administrative values from physical cells, recover the physical preorder transcript, and end with a visible unmarked cell. INDEPENDENT_LATE_QUOTAS.md gives an ordinary synchronized three-way construction for one nonflat family even when its three late parameters are independently and unpredictably supplied (only the BC parameter has a fixed lower floor). The prefix is constant, and after it all remaining gaps have height one; the suffix choices use quantities by the time their own headers are opened. This counts against a proposed negative route, not all potential countergraphs. MIDDLE_SLACK_HEADERS.md records the exact two maxima and local-visibility assumption for a separate middle-host construction.

W19NestSlackGeometry has passed: it handles the extra physical gap that can realize a strict dominating host. The new static slack clock and final assembly are separate. W19WordProjection, W19BoundedFreedom and W19NaturalFreedom are working sources for the run-word semantic bridge and for a replacement extraction proof; do not treat them as verified before their receipts.

## Proof map and lower-memory replay

FRONTIER_INDEX.md links the exact checked theorem names and separates classified exponents from game, geometry and graph prerequisites. W19FreedomBounds verifies ten ordinal-arithmetic statements supporting bounded branching instead of the false unrestricted freedom threshold. W19NestSlackClocks has passed four audits for the separate terminal cut. FIRST_RUN_EXTRACTION.md develops a different potential proof for the four-level negative case: retained first leaves of noninitial owner runs are not the earlier run-maximum labels. Its reversal, extraction, boundary padding and canonical ordered-graph translation must be checked under that exact convention.

The direct 3,442-line Chang port against the full FormalConjecturesUtil umbrella ended with OS exit -9 and empty output; that is not a successful Lean receipt and the downstream 591 port did not run in that chain. The original full source remains in the earlier draft snapshots. The split source package now follows the six original mathematical sections, preserves the proof bodies, makes previously file-private declarations visible within their namespace, and checks them one module at a time with narrow imports. It is a development package until all six modules, their audits, and the final corollary have passed. No initial-interval acceptance is claimed prematurely.

The countable fusion source reached a native build with only an unused-domain linter warning, and is being rerun cleanly. The uniform-rank proof is being rebuilt with the explicit ordinal-principality import. Await both independent receipts before using the combined graph normal form.

## Checked structural constraints on a true countergraph

W19CountergraphNormalForm.bounded_cofinal_independent_neighborhoods combines two proved facts on a countable double omega power with positive inner exponent. In every full suborder of a triangle-free graph with no full independent copy, one full subcopy simultaneously bounds the neighbors of each ambient vertex in its order. Yet the internal neighborhood ranks on that same subcopy are cofinal. Thus for each proper ordinal θ the subcopy has an internally independent set of type greater than θ inside one neighborhood and below one point. The vertex and its bound may depend on θ. Both proof ingredients have independent receipts: W19NeighborhoodFusion constructs the countable diagonal union; W19UniformRanks shows that a common rank bound instead gives a full independent transversal. This is a necessary condition on a negative example, not a contradiction.

W19NestSlack now verifies the complete split-terminal construction for arbitrary independent lengths, arbitrary bounded positive six profiles, and X_AB[0] ≥ max(X_AC). It supersedes the equality-only S(0) condition for this finite construction. W19OddFlatTail covers arbitrary three independent positive residual lengths at an odd clock start. W19WordProjection proves that actual consecutive nonempty runs with the given height maxima are read by the one-pair automaton. W19ObservedQuota and W19WeaveTokens also have clean independent actual-game source builds and audited declarations.

The alternative bounded-freedom extraction has passed in W19BoundedFreedom, W19NaturalFreedom and W19ShortlexFreedom, including the actual shortlex word carrier rather than just an abstract lex sum. These prove the precisely stated smaller-branching results; they do not prove the full partition verdict. The first-run candidate now discards the first run marker of EACH owner. The direct raw chronology test for X=23432, Y=1111 reports 18,918 states and 65,334 transitions in first-run-lca-receipt.json; that computation is separate from the kernel-checked four-level maximum-run certificate. The raw chronology Lean certificate and the unavoidable marked-subtree extraction are still distinct obligations.

## The β=ω prerequisite has a complete fresh receipt

All six W19ChangPart sections and the corollary W19ChangPositive.ordinalCardinalRamsey_omega_opow_omega have now passed fresh pinned native source builds, with empty output and seven standard-axiom audits. The theorem supplies every finite blue target m at ω^ω. This supersedes the earlier monolithic exit -9. The constructive proof is the previously accepted Milner–Larson implementation, split at the original author's section boundaries with unchanged proof bodies and narrower imports. It is an exact known-case prerequisite, not a solution to the three-summand frontier.

## Exact initial segment, fully checked

W19InitialRange.iff_before_first_open: for EVERY countable ordinal β < ω³, the original Ramsey predicate at ω^β is true if and only if β is 0, 1, 2, ω, or ω². The proof includes all transfinite ordinals below this boundary, not just a sample of five affirmative cases. It uses the genuinely checked Class B pinning negative theorem and the accepted positive implementations, freshly rebuilt at the pinned toolchain. The wrapper's source and all three audit declarations passed with no forbidden code and no custom axiom.

The β=ω² case is supplied by the accepted 591 proof at commit 618a8ba165fb9d0097808c5bf546444d1790f289, now freshly checked in fourteen closed namespace groups with unchanged proof bodies plus a canonical corollary. See W19TwoPart1…14, W19SchipperusTwoPositive and their individual receipts. The upper bound is STRICT: this theorem deliberately says nothing yet at β = ω³, much less at all mixed three-summand exponents beyond it. No whole-target official checker receipt, upstream submission, merge or prize is claimed.

## First-run triangle obstruction and extraction language (08:53 UTC)

`finite-model/W19FirstRunExclusion.lean` proves the finite word obstruction at arbitrary length for the 13-run, first-noninitial-marker pattern 23432/1111. The bitset closure certificate is kernel checked (`first-run-exclusion-receipt.json`). This is distinct from the 21-run max-height model. `W19FreedomProgram` and `W19MarkedForest` retain all filler leaves and put causal choices on marked leaves. The word obstruction alone does not prove absence of ordinal independent copies. `W19RunDecoder` separately verifies the accepted-591 run-end decoder. Target remains IN_PROGRESS.

## Four-level extraction and graph interfaces (09:01 UTC)

Every full subset of the concrete W4 carrier admits fixed-length seven-/six-request programs for the indicated tree shapes (`W19FixedLengthPrograms`). `W19PairEmission.realize` executes two such programs as thirteen sorted physical blocks with all leaves retained. `W19FirstRunGraph.triangleFree`, `W19FirstRunSemantics.nine_accept`, and `W19GraphSampling.arc_of_schedule` now check the actual graph, the nine-equation acceptance theorem, and numerical sampling respectively. The missing link remains the actual extracted pair's adjacency. Separately, `W19LateQuotaCertificate.sound` verifies one common word with all six exact profiles for three unbounded independent late quotas. No full-target result or upstream submission is claimed.

## Unconditional ordinal counterexample and punctured range (09:09 UTC)

`W19FourCoreNegative.negative` proves the actual ¬OrdinalCardinalRamsey (ω^(ω⁴)) (ω^(ω⁴)) 3 in every universe; the preceding extraction, scan, serialization, and triangle-free graph premises are discharged. `W19RangeFive.iff_below_five_except_three` now classifies all countable β<ω⁵ apart from β=ω³, where the positive values on the classified region are exactly 0,1,2,ω,ω². See FOUR_CORE.md and the final axiom receipts. The whole registered Erdos592 classification is still IN_PROGRESS; do not publish a batch PR for this partial result. Generalization to countable γ=δ+4 is in development; open three-summand game work is independent.

## Shifted alphabets and a live residual-game lemma (09:21 UTC)

The 44 W19 sources required for the four-core proof and root axiom audit at 4156b60 all match their published immutable Git blobs (`verification/FOUR_CORE_SOURCE_BINDING.json`). `W19SuffixAlphabet`, `W19SuffixBudget`, and `W19SuffixExtraction` prove the needed fixed-seed, seven-/six-request extraction on full sets of four layers over a coded countable alphabet, without a full-type premise on its image. A distinct open-core result, `W19DormantTransfer.protectPrimary`, transfers an actual winning adaptive residual through an unmarked exclusive child. Drafts of well-founded prefix trees, shift-band arithmetic and endpoint assembly are not verified declarations and must not be described as such.

## Source checkpoint for two growing proof paths (09:36 UTC)

`W19MarkedTape` now has a clean three-declaration audit: shared fresh choices and unilateral transfers work with arbitrary branching tapes. `W19SuffixNegative.lean` has a successful clean source compile, with its separate axiom audit pending at this checkpoint. The new prefix-tree representation, the proposed three-outer-layer and relative-trie extensions, and the later open-game modules are supplied as explicitly unverified drafts. The independent clean-room replay of the already checked four-core theorem reached 27/44 modules before being paused to avoid shared I/O contention. Published-blob binding covers all 44 source modules; the earlier final four-core compile and axiom audit are unchanged. See REPLAY_FOUR_CORE.md.

## Unconditional negative family for countable δ+4 (09:38 UTC)

`W19SuffixNegative.negative_lift`, `.negative` and `.finite_negative` have an empty-output native source check and four standard-axiom-only prints. Thus ¬R(ω^(δ+4)) for every countable δ, including every finite n≥4 as γ=n. For arbitrary target-universe δ use `W19CountableDownlift.add_four_transfer`. See SUFFIX_FAMILY.md for the construction and SUFFIX_FOUR_VERIFIED.md for all 30 audited declarations in its extension. `W19PlainWingFanning.noUnmarkedWing` is also checked for an adaptive open-core configuration. Neither result settles β=ω³ or the full target.

## Exact punctured range below ω^ω (09:40 UTC)

`W19SuffixRegion.iff_before_omega_omega_except_three` is verified in every universe: for countable β<ω^ω, β≠ω³, the true positive list is exactly 0,1,2,ω,ω². `W19SuffixRegion.negative_band` is also unconditional: if δ and β are countable and ω^(δ+3)<β<ω^(δ+ω), the answer is negative, with both interval endpoints excluded. The user’s complete root is still IN_PROGRESS. A separate integration review of the exact four-core graph is stored with verification. `W19RecordedChoice` now checks the accepted extension of an actual reached Architect digit; open-game classification does not follow from this lemma.

## Prefix representation, three-level extraction, and actual adaptive moves

The pinned kernel now verifies `W19PrefixRepresentation.represents` for every countable ordinal, with natural child numbers taken from finite actual paths. Arbitrary-depth extraction, three outer budgets and the true late-cursor replay have separate fresh receipts. The first-round packet proves that a reached winning A remainder must cut again on every complete increasing read; these results alone do not decide the open core or the original target.

## Three successor layers suffice after a positive countable prefix

`W19ThreeOuterNegative.negative` now gives the exact canonical negative relation at β=ω^(δ+3) for δ>0, including the previously uncovered δ=ω. `W19ThreeOuterRegion.negative_band` closes the left boundary of each shifted negative interval when δ>0. The proof does not decide β=ω³. `W19FourSummands` reduces general ClassE to four ordered blocks, conditionally; `W19FilterShadows` gives unconditional filter-based pruning. The full target remains unverified with two explicit research placeholders.

## Relative tree rank bound and independent graph coordinates

The rank argument now covers countable limits and the equality case of the ordinal bound. `W19RelativeRepresentation`, `W19RelativeBounds`, `W19RelativeLayer`, `W19ThinTop` and `W19SeededHits` are verified against their actual source subsets. Their combination for three arbitrary sorted CNF increments still awaits a complete kernel check. The two new adaptive game declarations establish a second mandatory source cut, not an open-core solution.

## All four-or-more expanded CNF summands are negative

`W19FourBlockNegative.countable_ClassE_negative` proves the complete canonical negative region for every countable β in every universe. `W19GlobalNecessary.at_most_three` proves that R(β) for countable β≥3 forces β=ω^γ with at most three expanded terms in countable γ. The historical ClassC positive theorem and the open ClassD still require full Lean proofs. The registered answer and its proof retain their two explicit research placeholders.

## Verified transfinite limit reduction and forced asynchronous mismatch

The 81-source clean replay of `W19GlobalNecessary` passed from the published ClassE commit. `W19OmegaRows.ramsey_iff_distinct_rows` now normalizes the first positive limit candidate at γ=ω. `W19BlockAvoidance.mixed` gives simultaneous full-type finite avoidance across countably many limit rows with cuts depending on each ordered pair. `W19ForcedMismatch.rootMismatch` proves that three real winning games reach a disagreement of pending depths. Branches at mismatched clocks and the full positive classification still require proofs.

## Complete physical replay on independent late quotas

`W19IndependentLateReplay.replay` starts at the three original winning root positions and constructs three shared vertices satisfying their promised payoffs for an explicit language. The ten-module receipt verifies 34 declarations. For γ=ω, `W19OmegaRowNormal.normalize` proves an actual full-type subcopy with independent rows and eventual row-to-row neighborhood bounds; `W19OmegaSparse.physical_copy` realizes strictly increasing traces with disjoint supports on different heights. The general positive one-/two-summand theorem and arbitrary three-summand verdict remain open in this worker.

## Removing the late-family bound

`W19CommonLateTriangle.edges` constructs an actual triangle from a winning common payoff whose histories lie in the delayed family X(k),Y(k), allowing every natural k. The unrestricted-shape game still needs analysis. For all finite heights, `W19DirectedCycle.fromRoots` forces an actual cyclic turn board with a uniquely oriented final handoff under the triangle-free assumptions. `W19FilterCycleExample.cycle` exhibits an actual triangle-free graph with cyclic iterated neighborhood decisions, ruling out a contradiction from the bare directed filter pattern. For the first limit case, `W19JointOmegaRows.normalize` supplies physical label separation and row-neighborhood bounds in one full copy. `W19OmegaBands` separates its ladder root and leaf labels. The upstream checker and catalog retain all eleven tracked blobs at the refreshed upstream head in `verification/PIN_REFRESH_1012Z.json`.

## Bounded blocks suffice in the first transfinite positive case

`W19CofinalRowBlocks.bounded_iff` gives a necessary and sufficient order-type test on arbitrarily late physical rows for any subset of the limit carrier. `W19BoundedDiagonal.ramsey_iff` reduces the entire γ=ω positive goal to an independent union of bounded increasing blocks of rank ω^(ω^n) in distinct increasing rows. Every full solution contains such a family. A uniform construction of a countable mutually independent family is still missing.

## Shared roots, finite observations, and bounded independent sets

`W19OmegaBinaryScene.physical_profiles` realizes two prescribed bounded cut profiles on one actual vertex using the two opponents' physical streams. The eight-module ClassC packet and outstanding successor rules are recorded in `CLASS_C_OMEGA_HANDOFF.md`. `W19DiagonalTable.diagonal` forces the first n of countably many finite observations at the n-th exposed Builder option on one thinning. `W19ExactInstruction.sound` produces one actual common leaf and preserves both live wins for arbitrary fixed complete records. Their precise composition obligations and test inputs are in `finite-model/CUT_DEPTH_AND_DIAGONAL_HANDOFF.md` and `FIXED_SHAPE_CONTINUATION.md`. For the first limit, `W19ObstructionChain.obstruction` characterizes absence of a full independent set exactly by well-foundedness of inclusion extensions of bounded independent pieces with increasing certified ranks.

## Arbitrarily long finite obstruction chains

`W19FiniteObstructions.arbitrarily_late` constructs arbitrarily long chains of properly nested independent subsets, of exactly the prescribed ranks, above any chosen physical height in the independent-row normal form. A full independent set is equivalent to an infinite chain by the preceding checked `W19ObstructionChain.obstruction`. Finite initial pieces may live in a single large row. `RESEARCH_CONTINUATION.md` records reproducible entry points for the remaining positive and unrestricted three-summand arguments.

## Two independent checks on the latest proof corpus

At dacc5d967838cabf1570ea26d68a392c2cde5948, Lean jointly imported 253 precompiled helper modules and reported the axiom dependencies of all 1,033 audited declarations; only the three allowed standard axioms occurred. A separate empty-output-directory rebuild compiled all 49 worker sources for the full late-family triangle result with a successful root audit. All its inputs match immutable Git blobs. The worker inventory binds 503 source and audit files. `WORKER_VERIFICATION.md` distinguishes the two methods and the earlier 81-source negative replay. The complete canonical conjecture remains open.

## First scientific milestone after generation 2 acquisition

`W19ExactFinish.finishExact` closes all three original pair-game payoffs for arbitrary fixed records at a valid C finish, including a live AB tail. `W19ExactFinishRegression` reaches that case on the concrete 33-move original root history with clocks (13,17,17) and unread A/B marks. `W19ObstructionRanks.late_high` proves that any well-founded counterexample obstruction has arbitrarily high finite ordinal ranks even at independent sets of exact order type ω in arbitrarily late physical rows. The actual new operations claim was acquired with the official planner at e839e333d96322aab1e412e1b0d2af6b1ccd3001. All eleven tracked inputs still matched at upstream 326744c66d19f2a8760e5a7160f4ff06480fca5e. The global clock induction, the unrestricted shape analysis and the original theorem remain open.

## Each of the three event owners preserves the other pair

`W19ExactEmissions.emitA`, `emitB`, and `emitC` verify a fresh or resumed local action with both endpoint mask bits checked, returning the real pair wins while preserving the third game. Four declaration audits passed. The scientific worker has resumed under operations generation 3. Work on the five-event fixture continues.

## Complete fixed-record event-word soundness and hosted verification request

`W19ExactWord.certificate` proves that any event word accepted by the executable three-clock interpreter forces a triangle for the original winning fixed-record payoff. It covers arbitrary finite words, clocks and masks, including early C closure. `FIVE_EVENT_REFERENCE.json` is the first checked fixture, including rejected alternatives. The new remote-check driver and branch-specific read-only GitHub Actions workflow request an independent hosted rebuild for `W19ExactFinish` and `W19ObstructionRanks`. Hosted check results must be observed on the exact pushed commit.

## Hosted verification and the first exhaustive small physical profiles

GitHub Actions run 47318763436 at 0886e1aa155f40388baff9305060e9645a1e235a successfully rebuilt 79 Git-bound source inputs from an empty worker object directory and audited both selected roots. `verification/HOSTED_CHECK_0886.json` contains complete native output and the verified artifact digest. Independently, the two- and three-left-leaf modules check 3 and 27 distinct proposed words. `W19SimultaneousTables` aligns finite observation prefixes across actual heterogeneous winning games at the same exposed option. `W19UniformAvoidance.allFinite` forces avoidance of any finite checked family on one common subsequence. The wins may depend on the chosen finite family. The physical root table extraction and positive-table enumeration are ready for the bounded-case join.

## Genuine inside root traces with at most four cuts

`W19InsideFiveCuts.triangle` forces a physical triangle in any original winning payoff whose accepted actual traces are inside with at most four left cuts. A separate replay covers the unique 1/0 record, plus 273 kernel-checked words for 2/1, 3/2 and 4/3. Table completeness applies to real root reads and the chronological weave. `W19InsideFiveCuts.thin` preserves a winning restricted payoff on one subsequence and eliminates all 274 paired records. Every remaining accepted inside trace has at least 5 left and 4 right cuts. Full argument in `SMALL_INSIDE_TRACES.md`. The isolated new graph witness draft is the next hosted check request.

## Graph specialization and two actual successor-label profiles

`W19FiveCutGraphWitness.unavoidable` constructs a strengthened original root win and an actual physical inside trace with at least five left and four right cuts whenever the payoff sits in a triangle-free graph. The initial draft omitted the simple graph clique import. Adding the explicit Mathlib import fixes elaboration in the pinned native checker. The same fixed source is staged in drafts/ for a hosted replay. `W19OmegaSuccessorLabels.shared_node` realizes two independently prescribed successor index sets at one actual positive-arity node, with a common final cap and disjoint opponent supports. `W19EmptyTrace.zeroZero` separately realizes the zero/zero outside-direction case.

## Full records and escaping cut counts

For an arbitrary winning marked height-three root payoff, W19FixedOrEscaping proves that either one exact pair of full Architect records supports a winning payoff on a subsequence, or on a single subsequence each prescribed cut bound can be excluded by a winning subpayoff. In the latter case every accepted physical trace of that subpayoff has more than the prescribed number of left cuts. The strategies can depend on the bound. An exact fixed record supporting a triangle-free winning payoff admits no accepted finite event word. The separate limit-exponent progress W19OmegaGlobalCuts and W19OmegaChildSchedule realizes two marked views on a common terminal clock and coherent scheduled labels for every child and filler of a single root. W19OneZeroTrace verifies the physical inside boundary case. Neither dichotomy alternative has been ruled out in general. The original target still has two placeholders.

## Arbitrary finite physical schedules and independent hosted graph check

W19TreeScheduleCertificate.acceptsSchedule compiles any three finite masked physical trees and a legal chronological itinerary with six matching projected records into an event word accepted by the original interpreter. The companion triangle theorem realizes all three edges under the original fixed-record win. The itinerary remains a mathematical hypothesis. W19RecordMass identifies the sum of a physical digit record with its exact cut count. At the first limit exponent, W19OmegaTwoSuccessors and W19OmegaSuccessorScene realize the two-level cuts and strict preorder on a common physical carrier. The bounded local compatibility is independent of a global game strategy. W19OutsidePivot verifies an adaptive shared pivot and continuing game witnesses, with synchronization before that pivot still unresolved.

GitHub-hosted run 47321004732 checked the corrected draft W19FiveCutGraphWitness on source commit cc9c3d12ed92c1f4e6a3013c6823991b9625bf60. The preceding build identified a missing Clique import. The corrected run rebuilt 68 inputs over 72 clean commands. Its ZIP digest and every compiler output stream were independently matched against the downloaded artifact. The full native receipt is in verification/HOSTED_GRAPH_WITNESS.json. This checks a helper and does not check the full Erdős target.

## Runtime pins and publication

Lean 4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`; Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Foreground runtime was `/workspace/scratch/993f2fea07fd/lean-env`; local verifier `/workspace/scratch/32a809a87589/lean-verifier`. Reuse compatible installations rather than duplicating multi-GB caches; rediscover after resets.

For a genuinely complete proof, refresh upstream main, exact target and checker pins, prepare a clean submission containing only required Lean files, run the unchanged checker and independent audit, then publish through the authorized fork/upstream route. Reconcile ambiguous HTTP errors before retrying. Partial work must never receive READY_FOR_PUBLISH or a full-target solution PR.
