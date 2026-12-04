# Checkpoint 18: a path excluded and stronger arithmetic families

**The original JSP-000899 / Erdos1082.erdos_1082.parts.i and the full eighteen-site case remain open.** This checkpoint saves independently reviewed partial proofs and eight successful root replays. It claims no original-target Lean proof, Justin solution submission, upstream solution PR, merge, award or payment.

## Thirteen-endpoint forests: completion and path exclusion

Checkpoint17 excluded every cyclic diameter graph at thirteen endpoints under the eighteen-site/eight-distance hypothesis. The [forest-completion theorem](resume_20261204/matching_rigidity/thirteen_forest_geometry.md) now describes all residual incidence patterns: add a shorter five-step chord opposite each missing near-opposite edge. The augmented graph is one odd cycle with leaves. A forest with c components is obtained by deleting c of its short core edges. The exact enumeration gives76,120,84,38,8,1 candidate patterns for c=1,...,6, totaling327. These are combinatorial candidates, not realizability claims.

For a connected tree, eleven genuine common-parent angles determine all thirteen sites through the twelve unit edge vectors. A clean five-step interval cannot have rank five, by the already certified six-site/two-arc obstruction. The [complete path exclusion](resume_20261204/matching_rigidity/thirteen_no_path.md) shows every connected candidate of maximum degree two is impossible. Its unique embedding has153 rank words. All42 binary representatives are eliminated by exact resultants and Sturm counts; the final apparent quartic forces two sites to coincide. Of50 ternary representatives,48 reduce to rational bivariate projections with no surviving roots, and two contradict a direct sine identity.

Root read all model and elimination code and replayed the exact outputs. An independently implemented Laurent model checks all11,934 squared chord identities across the153 words. [Independent path audit](resume_20261204/concurrent_review/thirteen_path_audit.md) · [Root forest/path review](resume_20261204/review/forest_path_root_review.md).

This checkpoint establishes that a connected thirteen-endpoint forest must branch. A newer proposed exclusion of all connected trees is undergoing separate review and is not asserted here. Disconnected forests and smaller endpoint counts still require work, even if that newer result passes.

## Cubic conductor descent

The [order-three descent theorem](resume_20261204/global_forcing/cubic_conductor_descent.md) treats the normalized cyclotomic-unit family. When nine divides the conductor, the automorphism multiplying its generator by a cube root is genuinely order three. A maximal affine agreement supplies at least three fixed anchors after a coordinate normalization that preserves the field automorphism. The possible orbit bearings force collinear or equilateral orbits, whose centers and circles sharply restrict the remaining sites.

The final eighteen-site counting case is excluded by comparing coefficients of a-u*t+v*t^2 at the three cube roots. Six oriented center differences would have to lie in a set of at most four values. Otherwise the configuration is on a circle together with its center, where the target holds. Consequently a hypothetical counterexample descends by one factor of three, repeatedly until only one factor remains. The final factor of three is not removed by this theorem. [Independent audit](resume_20261204/concurrent_review/cubic_conductor_audit.md).

## Two finite-field certificates give actual cardinality bounds

The [paired conductor theorem](resume_20261204/global_forcing/conductor35.md) studies units in Q(zeta_(5*7^a)) and Q(zeta_(7*5^a)), for arbitrary a>=1. At the corresponding ramified prime, conjugation is the qth-power map in a field of q^2 elements. The unit directions force every residue difference into one explicit multiplicative subgroup. A clique containing0,1 and a point outside the q-element subfield has the following certified bounds:

| Residue characteristic | Field size | Off-subfield third points | Independent sets in each common-neighbor partition | Clique bound |
| --- | ---: | ---: | --- | ---: |
| 7 | 2401 | 72 | 8 in60 cases;9 in12 cases | 12 |
| 5 | 15625 | 156 | 12 in146 cases;13 in10 cases | 16 |

All228 explicit partitions are saved. Root replayed both the source table verifier and independently written verifiers in alternate cyclotomic field presentations. They check field bijections, exhaustive third-point coverage, exact common-neighbor sets and every within-block nonedge.

When all residue sites are in the subfield, the actual sites descend to the pure p-power field. Their unit differences inject them into F_p. The [cardinality corollary](resume_20261204/global_forcing/conductor35_cardinality.md) therefore gives n<=12 in Q(zeta_(5*7^a)) and n<=16 in Q(zeta_(7*5^a)), without any assumption on the number of distances and without the earlier finite geometry classification. These caps concern configurations in the stated normalized fields. They are not cardinality caps before a conditional geometric conductor descent. [Independent audit](resume_20261204/concurrent_review/conductor35_audit.md).

## Incidence geometry removes a characteristic restriction

The [lifted-line theorem](resume_20261204/global_forcing/cm_lifted_lines.md) takes a p-primary direction subgroup of index m. Each quotient color at a pin lies on one affine line over K0=Q(zeta_(p^a)). A generic projection preserves this finite incidence structure in the complex projective plane. At most m determined lines pass through any pin; an outside pin bounds the points of each line by m. Langer's published incidence inequality then yields the alternative: all normalized sites are in K0, with n<=p, or n<=3(m-1). No lower bound on the residue characteristic is needed.

For Q(zeta_(3*5^a)) this gives n<=15. The manuscript also provides an independent weaker bound16 by lifting the finite affine-plane incidences and applying Hirzebruch's original inequality. Root and the independent reviewer checked the exact hypotheses in both primary papers. These are external mathematical prerequisites, not newly formalized Lean lemmas. [Independent incidence audit](resume_20261204/concurrent_review/cm_lifted_lines_audit.md) · [Root arithmetic review and source details](resume_20261204/review/conductor_extensions_root_review.md).

Combining cubic and dyadic descent with this result and the earlier large-characteristic slope theorem proves the target for CM-unit conductors whose odd part is3^b*p^a, with p an odd prime and positive a,b. At p=5 the bound15 applies; at p>=7 the residual-slope theorem has m=6<p. This broadens the proved arithmetic family while leaving arbitrary palettes open.

## Verification and continuation

The [root replay receipt](resume_20261204/review/forest_and_conductor_root_replay.json) binds eight exit-zero runs, exact reference matches and all source hashes. The seven earlier partial Lean sources and receipts are unchanged. The new results here are ordinary proofs supported where indicated by exact arithmetic checks, not a full-target Lean solution.

Work continues on all connected forest patterns, disconnected forests, and broader distance-palette arguments. No original solution PR is ready. Both W05 worker generation17 and exact-target operations generation2 remain actively owned by the same run. The committed checkpoint, proof files, audits and checker data preserve progress for continuation without overlapping another worker's claim.
