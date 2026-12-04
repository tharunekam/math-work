# What is proved for the canonical Erdős 592 target

For countable β write R(β) for the actual registered proposition
OrdinalCardinalRamsey (ω^β) (ω^β) 3. The worker's status is IN_PROGRESS.
Target.lean still has its two explicit research placeholders. No local helper
receipt is an official checker result for the full target.

## Ordered half-graphs and the first open exponent

For all countable exponents β, in every universe, R(β) fails exactly when there exists a triangle-free graph on α = ω^β in which every full suborder S contains one induced infinite half-graph with two increasing, fully separated sides. Its image has type ω+ω. The cross edges satisfy aᵢ ∼ bⱼ exactly when i ≤ j. The theorem also holds locally on any prescribed S of type at least α under local triangle-freeness. [W19HereditaryOrderedLadder.ordered_iff](lean/W19HereditaryOrderedLadder.lean)

For every countable ordinal α, all triangle-free graphs on α without an infinite half-graph have a full independent set exactly when α is zero or an omega power. On a decomposable α, a cut into two smaller blocks gives an explicit stable bipartite obstruction. [W19StableClassification.classification](lean/W19StableClassification.lean)

At the first open exponent β = ω³, the 7/6 trace edge anchors pentagons over one full opposite set T inside the prescribed S. The same T contains an induced hexagon and an induced infinite half-graph. Actual such hereditary half-graph counterexamples exist unconditionally in the known negative classes B and E. [First-open anchored criterion](finite-model/W19FirstOpenHalfGraph.lean) · [Known negative examples](finite-model/W19WitnessNonvacuity.lean)

The four-level first-run graph cannot be transferred by restricting the proper gap alphabet at each vertex to three codes. Such a recoding is bipartite even when codebooks vary by vertex. A different obstruction rules out applying a single height quotient directly to both target profiles. All 81 proposed quotients have reproducible physical triangles. The mixed fixed-record family X=P++[1,2,3,2,1], Y=P++[3,1,1,1] is excluded for every ternary common prefix P by physical shared-opening grafting. [Vertexwise recoding theorem](lean/W19TernaryGapProjection.lean) · [Mixed trace exclusion](finite-model/W19MixedTailResidual.lean)

## Current frontier for the three-term case

The target asks for every countable β. The first open exponent is β = ω³, whose graph has order type ω^(ω³). A strictly stronger hypothesis on the graph can give an actual independent full copy there.

| Scope | Verified outcome | Lean declaration |
|---|---|---|
| Any countable nonzero γ, α = ω^(ω^γ), in every Lean universe | A triangle-free graph on α has an independent subset of type α inside every full suborder containing no induced pentagon. Every countergraph consequently contains an induced pentagon in every full suborder. | [W19UniversalPentagonRamsey](lean/W19UniversalPentagonRamsey.lean) |
| Any countable nonzero γ in any universe, α = ω^(ω^γ), inside any well-ordered triangle-free host | Every suborder of type at least α either has an independent subset of type α or contains each ordered induced K(k,δ) for finite k and proper δ. On the canonical carrier, if a full suborder has no such independent subset, one fixed edge supports these bicliques on opposite vertices of induced pentagons. | [W19UniversalBicliques](lean/W19UniversalBicliques.lean) |
| Any countable nonzero γ, α = ω^(ω^γ) | Every full suborder of a triangle-free graph on α has a full independent subset or contains an induced copy of the disjoint union of countably many pentagons. The copies are strictly ordered and can be placed above arbitrary prescribed floors. | [W19InfinitePentagonRamsey](lean/W19InfinitePentagonRamsey.lean) |
| Any countable nonzero γ, α = ω^(ω^γ) | Every full suborder of a triangle-free graph on α contains an independent subset of type α or an induced six-cycle. In the countergraph case one can choose countably many mutually anticomplete hexagons in increasing blocks, above prescribed floors. | [W19InducedHexagons](lean/W19InducedHexagons.lean) |
| The first open carrier, ω^(ω³) | The negative Builder outcome yields an independent full copy. A countergraph forces a positive inside edge with at least 7 left cuts and 6 right cuts. Every numerical move on the actual trace lies on the winning sequence within any prescribed infinite reservoir. | [W19BuilderCaseComplete](lean/W19BuilderCaseComplete.lean) and [W19SevenCutCountergraph](lean/W19SevenCutCountergraph.lean) |
| The first limit carrier, ω^(ω^ω) | The negative Builder outcome yields an independent full copy. All outside wins and first branchings directly into leaves are excluded. Mixed inside games with higher crossed branches remain. | [W19LimitBuilderCase](lean/W19LimitBuilderCase.lean), [W19LimitInsideReduction](lean/W19LimitInsideReduction.lean) and [W19MixedLeafSplitExclusion](lean/W19MixedLeafSplitExclusion.lean) |

The flat-right fixed-record game is now decided for every nonempty ternary left gap profile of every finite length. In every successful trace of a triangle-free fixed inside win, the right physical table has at least one gap of height 2 or 3. The clean [original game proof](finite-model/W19AllFlatOne.lean) and [fixed-trace theorem](lean/W19NonflatRightWin.lean) use the same actual game records. The varying-record case remains open.

The six-left/five-right layer has 19,683 physical table pairs. A proof by cases covers 19,024 with general lemmas. Lean checks explicit move words for each of the remaining 659. Together with the 2,461 earlier cases, this excludes 22,144 records. The counts and proofs can be checked against the [new table manifest](finite-model/SIX_TABLE_ANALYSIS_VERIFIED.json) and [earlier physical key inventory](research-notes/six-cut-inventory/README.md). The [cross-host handoff](finite-model/CROSS_HOST_SUCCESSOR.md) identifies fixed records that escape several sufficient criteria. Increasing the number of checked finite plays alone does not prove the unbounded game. The finite sides and ordered right sides of the forced bicliques can vary across the size parameters.

## Results that can be used directly

| Hypothesis | Conclusion | Exact checked declaration |
|---|---|---|
| Countable β=ω^γ with at least four expanded Cantor terms in γ | R(β) is false for the entire negative four-or-more-summand class | [W19FourBlockNegative.countable_ClassE_negative](lean/W19FourBlockNegative.lean) |
| Countable β≥3 satisfying R(β) | β=ω^γ with γ countable and at most three expanded Cantor terms | [W19GlobalNecessary.at_most_three](lean/W19GlobalNecessary.lean) |
| All countable β below ω³ | R(β) exactly for β ∈ {0,1,2,ω,ω²} | [W19InitialRange.iff_before_first_open](lean/W19InitialRange.lean) |
| Countable β < ω^ω, except β=ω³ | Positive exponents are exactly 0,1,2,ω,ω² on this entire punctured initial range | [W19SuffixRegion.iff_before_omega_omega_except_three](lean/W19SuffixRegion.lean) |
| Positive countable δ, countable β with ω^(δ+3) ≤ β < ω^(δ+ω) | R(β) is false including the lower endpoint | [W19ThreeOuterRegion.negative_band](lean/W19ThreeOuterRegion.lean) |
| Countable δ and β with ω^(δ+3) < β < ω^(δ+ω) | R(β) is false throughout the open interval | [W19SuffixRegion.negative_band](lean/W19SuffixRegion.lean) |
| Countable β < ω⁵, except β=ω³ | R(β) exactly for β ∈ {0,1,2,ω,ω²} on this punctured range | [W19RangeFive.iff_below_five_except_three](lean/W19RangeFive.lean) |
| β=ω^(δ+4), for countable δ; in particular all finite n≥4 in β=ω^n | R(β) is false. Four outer word layers over a countable coded alphabet carry the explicit countergraph | [W19SuffixNegative.negative_lift and finite_negative](lean/W19SuffixNegative.lean) |
| β = ω⁴ | No triangle-free graph partition relation R(β); explicit counterexample in every universe | [W19FourCoreNegative.negative](lean/W19FourCoreNegative.lean) |
| β < 3 | R(β) | [W19Specker.countable_ClassA_positive](lean/W19Specker.lean) |
| β = ω | R(β), and in fact every finite blue target | [W19ChangPositive.ordinalCardinalRamsey_omega_opow_omega](lean/W19ChangPositive.lean) |
| β ≥ 3, β countable and not additively principal | Not R(β) | [W19ClassBNegative.countable_ClassB_negative](lean/W19ClassBNegative.lean) |
| Same hypotheses | ω^β pins ω³ (in the full-suborder/image sense) | [W19ClassBNegative.countable_ClassB_pins_cube](lean/W19ClassBNegative.lean) |
| Three expanded CNF summands | Exact representation with a ≥ b ≥ c, including repeated or unequal terms | [W19ThreeSummands.countable_ClassD_iff_three_summands](lean/W19ThreeSummands.lean) |
| All countable three-summand exponents | Their uniform positive conjecture is equivalent to the three-variable canonical statement at threeBlocks(a,b,c) | [W19TransfiniteLayers.all_three_iff](lean/W19TransfiniteLayers.lean) |
| Arbitrary positive bounded profiles and independent pair sizes, with X_AB[0]=max(X_AC) | One actual finite event word simultaneously attains all six profiles and its clocks are legal | [W19NestFirst.certificate and W19NestFirst.sound](lean/W19NestFirst.lean) |
| X_AB[0] ≥ max(X_AC), with arbitrary independent sizes and bounded positive profiles | The split terminal cut gives a single six-profile certificate even for strict dominance | [W19NestSlack.sound](lean/W19NestSlack.lean) |
| Same three pair profiles with first heights Y followed by t | A certificate works for every positive bounded variable word Y | [W19AlignedRounds.aligned_sound](lean/W19AlignedGeometry.lean) |
| Concrete four-level profile in [FOUR_RUN_OBSTRUCTION.md](finite-model/FOUR_RUN_OBSTRUCTION.md) | No shared word of any finite length drives all three maximum-run automata to acceptance | [W19FourRunCertificate.no_accepting_stream](lean/W19FourRunCertificate.lean) |
| Three height-three root wins with the independently variable shape restrictions in LATE_REPLAY_COMPLETE | Three shared physical vertices meet all three payoffs, including every adaptive header and late quota | [W19IndependentLateReplay.replay](lean/W19IndependentLateReplay.lean) |
| First transfinite one-summand case γ=ω | A full ordered subcopy has independent rows and eventually bounded cross-row neighborhoods | [W19OmegaRowNormal.normalize](lean/W19OmegaRowNormal.lean) |
| Finite list of neighborhoods in a genuine triangle-free graph with no independent copy of its whole principal type | Removing the list from any full suborder leaves its order type unchanged | [W19NeighborhoodPruning.full_avoid](lean/W19NeighborhoodPruning.lean) |
| A countable double omega power, with a triangle-free graph lacking an independent copy of full type | On a single full copy, each ambient neighborhood is individually bounded, yet the ranks of internal independent neighborhoods are cofinal | [W19CountergraphNormalForm.bounded_cofinal_independent_neighborhoods](lean/W19CountergraphNormalForm.lean) |

The four-level program now has two further checked ingredients: [fixed outer-length programs on every full subset](lean/W19FixedLengthPrograms.lean) construct the exact marked trees, and [a symmetric triangle-free graph](finite-model/W19FirstRunGraph.lean) uses the first leaves of noninitial runs. [Sampling](lean/W19GraphSampling.lean) proves a strictly ordered physical schedule reads in precisely the intended order. [The four-level proof](FOUR_CORE.md) now establishes that these very vertices are adjacent in this same graph. This discharges the negative case β=ω⁴; the β=ω³ case remains open.

These results have different scopes: the initial rows decide values of R; the
pinning map explains the negative case and the ordinal equivalences identify the mathematical family; the game and pattern results
give ingredients. In particular no finite event certificate alone quantifies
over winning adaptive strategies.

## Remaining mathematical work

1. The first open β is ω³. The three-summand family comprises β=ω^γ with
   γ=ω^a+ω^b+ω^c, a ≥ b ≥ c. The ordered graph itself has type ω^β.
   A result only for a=b=c=0 does not classify the mixed cases.
2. Prove the one- and two-summand positive theorem for general countable
   parameters in Lean. The two accepted examples are available in the worker
   sources. The first limit case γ=ω now reduces exactly to triangle-free
   graphs on the dependent sum of finite-height word spaces in which
   every individual height is independent. The [proof](lean/W19OmegaRows.lean)
   gives an increasing embedding into the next height.
3. The full four-or-more-summand negative theorem has a clean independent
   build from all 81 published sources. The [construction, source binding
   and receipts](RELATIVE_TRIES.md) supersede the four-level construction
   tasks in earlier progress notes.
4. For the three-level positive direction, connect a winning graph strategy
   to compatible physical moves before all future quotas are disclosed.
   The flat-signature theorem is static. The nonflat family in
   [INDEPENDENT_LATE_QUOTAS.md](finite-model/INDEPENDENT_LATE_QUOTAS.md) has a causal constructive triangle for that
   particular shape, allowing three independent late parameters. General
   shapes, earlier irreversible selector decisions and mixed transfinite
   layers are not covered.
5. For a negative answer at a three-summand value, exhibit a graph that is both triangle-free
   and unavoidable in every full copy. A payoff with unbounded late choices,
   a graph with all neighborhoods bounded, or an example with small
   independent sets does not suffice separately.

## Further reductions on the positive cases

For γ=ω, [W19BoundedDiagonal.ramsey_iff](lean/W19BoundedDiagonal.lean)
reduces the goal to an independent union of prescribed bounded blocks
on strictly increasing physical rows. [W19JointOmegaRows.normalize](lean/W19JointOmegaRows.lean)
produces separated physical supports and eventual bounds on individual
vertices' neighborhoods in a single full-type copy. The proof still needs
simultaneous independence across the sequence of blocks.

For the first three-summand case, [the common late-family replay](COMMON_LATE_TRIANGLE.md)
proves that a winning common payoff supported on the specified infinite
family with any natural k yields actual physical triangle edges. The
[directed cycle theorem](finite-model/DIRECTED_CYCLE.md) forces cyclic
turns at a finite stage for unrestricted finite-height plays under the
triangle-free hypotheses. [W19FilterCycleExample.cycle](lean/W19FilterCycleExample.lean)
realizes a cyclic orientation of iterated adjacency in a triangle-free
graph. Further information on the underlying scripts is needed to rule
out an unrestricted winning payoff.

## Verification and replay

The run's lean/ directory contains verified helper sources and accompanying
Audit modules; verification/<module>/ contains source hashes, the original
compiler output, exact pins and exit codes. Independently checked actual-game
modules under finite-model/ have per-module receipts and replay scripts.
Drafts are deliberately separate. A newer checked copy in lean/ supersedes
the old draft snapshot. For changing work, read the latest worker STATE.json
and the newest section of CONTINUATION.md before replaying a proof search.

Before any publication, fetch current upstream main and checker pins, verify
the resolved genuine answer and exact original theorem with the unchanged
official checker, and keep all worker research artifacts off the submission
branch. Only that step can justify marking the full target ready.
