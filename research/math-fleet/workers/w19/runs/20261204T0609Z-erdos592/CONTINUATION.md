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

## Runtime pins and publication

Lean 4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`; Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Foreground runtime was `/workspace/scratch/993f2fea07fd/lean-env`; local verifier `/workspace/scratch/32a809a87589/lean-verifier`. Reuse compatible installations rather than duplicating multi-GB caches; rediscover after resets.

For a genuinely complete proof, refresh upstream main, exact target and checker pins, prepare a clean submission containing only required Lean files, run the unchanged checker and independent audit, then publish through the authorized fork/upstream route. Reconcile ambiguous HTTP errors before retrying. Partial work must never receive READY_FOR_PUBLISH or a full-target solution PR.
