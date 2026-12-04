# Vega13 H2 proof progress

The exact target remains in progress with one unresolved final theorem in Candidate.lean. No complete target proof or upstream submission is claimed.

## Kernel-verified support

- `support/WitnessCore.lean` proves the finite-graph fill-one-vertex witness and its ordered quadratic cost identity, then derives the half-mass and homogeneous certificate interfaces.
- `support/VegaGraph.lean` proves symmetry and irreflexivity of the exact 13-vertex adjacency, validates 21 independent sets, derives homogeneous independent-set and pentagon constraints, and expands the weight sum.
- Both files compiled under Lean 4.33.1 and the exact pinned Formal Conjectures / Mathlib dependencies. The receipts record exit zero and only `propext`, `Classical.choice`, `Quot.sound`. VegaGraph has one nonblocking tactic-style warning, retained transparently in its receipt.

## Remaining mathematics

Find an exhaustive low-cost witness cover for all nonnegative normalized weights satisfying the exact H2 hypotheses. Numerical LPs are discovery tools only. Final regional identities must be rational and checked by Lean. A regional pair-and-crown construction is under parallel development.

## Coordination

Post-claim fleet race audit found only w22 for this exact target. The separate w17 claim concerns a different 16-vertex graph. Historical mo-393297 tracking was marked blocked as a withdrawn duplicate through the unchanged central planner; no other active task was altered.

## Pair-region milestone

`support/PairRegion.lean` proves an exact polynomial bound for F={p2,p3,t0,t2,t3,t5,t6}, partial vertex t7, when the core-pair mass u is at least11S/50 and at mostS/2. Its five-term rational certificate verifies all91monomial coefficients and the Lean kernel checks the identity by `ring`. Endpoint feasibility and exhaustive domain coverage remain separate obligations.

Numerical polytope discovery found2061vertices of the38linear constraints and tested all fractional endpoints on these plus2000convex-combination samples. The largest observed minimum ordered cost was1/25 on degenerate five-cycle boundaries. This is search evidence only, not exact vertex enumeration or proof of coverage.

## Scaled-crown construction

`support/CrownCore.lean` proves a generic half-mass construction taking full isolated core mass and scaling two bipartite crown classes to fill the remainder. It proves both the exact ordered crown energy and the Mantel upper bound, including the zero-crown edge case. All five audited lemmas compile cleanly with the standard three axioms. The exact-energy interface retains missing-edge improvements for the remaining region search.

The official canonical prerequisite and all 8,991 dependency jobs completed successfully under the pinned toolchain. Existing upstream style warnings did not prevent this dependency build; this is not a final candidate checker receipt.

## Canonical interface and structural refinements

`support/CanonicalScaffold.lean` compiles the support proofs under the exact required canonical import, packages all nine original H2 assumptions without weakening them, and proves the exact target wrapper conditional on the remaining universal sparse-half solver. That solver is still unproved. All 16 audited declarations use only the three standard axioms.

`support/BipartiteRegion.lean` adds four checked polynomial inequalities for skewed bipartite sides, a missing cross-edge, and the resulting scaled crown bound.

The five core-pair construction criteria give 32 explicit linear complement cases. Exact integer forms are recorded in `discovery/complement-cells.json`; LP centers and endpoint shortlists are numerical search aids only. All 32 remained numerically feasible, so none was discarded.

An expanded search enumerated 1,852 induced bipartite patterns with an isolated set. Complete-bipartite capacity bounds cover 4,009 of 4,061 tested weights; exact-edge scaled-crown bounds cover 4,057, and their union covers every tested weight. These finite tests do not prove domain coverage. Only 1,184 tested weights satisfy the strict independence inequalities; 48 of those need the exact-edge improvement over the complete-bipartite cap. In particular, the simple u>=1/5 and color>=1/5 branch lies on an excluded independence boundary and must not be counted as strict-domain progress.

## Mixture and actual-cap interfaces

`EndpointMixtures.lean` proves that a nonnegative mixture of feasible endpoint margins yields an actual sparse half, using a positive-weight nonnegative endpoint. `GreedyCrown.lean` proves arbitrary bipartite pattern constructors with exact chosen color masses and the bound Q<=2xy. `GreedyCrownCap.lean` adds the actual polynomial-cap interface used under H2; it derives fitting of I and the whole first color directly from strict independence. All sources have clean pinned-toolchain receipts and only the standard three axioms.

The threshold corollary with isolated mass>=1/5 and color mass>=1/5 is retained only as a general finite-graph lemma; those two conditions cannot jointly hold under H2 strict independence. The actual cost-cap interface is the relevant one for strict admissible weights.

The exact region tree for complement case0 is still incomplete. Hundreds of rational leaves and exact linear-contradiction leaves are independently checked, but open branches remain. A compact quadratic certificate checker is being developed because decimal multipliers alone would exceed one upstream proof file's size limit. No full target or full case completion is claimed.

## Exact certificate execution and durable search snapshot

`support/Leaf00.initial.lean` is the first kernel-checked concrete mixed-endpoint polynomial certificate. It clears all rational denominators, proves the 83-generator identity by `ring`, proves every generator nonnegative, and derives a nonnegative margin among six endpoints. The file has only the three standard axioms; its receipt transparently retains documentation/deprecation/unused-variable style warnings. The concrete graph wrapper is still being integrated separately.

`support/QuadraticCertificate.lean` proves a generic executable checker for integer quadratic matrices, products, squares, and density generators. Its kernel-checked soundness theorem infers polynomial nonnegativity from coefficientwise nonnegative residuals; residual coefficients are computed rather than stored. This supports much smaller certificates with rounded integer multipliers, without trusting a numerical solver.

The lossless archive `search-checkpoints/cell00-partial-audited-564-leaves.tar.xz` includes an immutable independently audited tree, all 564 original exact rational leaf certificates, 105 exact linear closures, eight explicit pending regions, and the search/verifier code. The archive and manifest digests are recorded. This is a partial search checkpoint, not a completed case or H2 proof. Later running search may have additional leaves beyond this immutable snapshot.

The 32-cell outer partition was also independently checked against all 28 exact graph edges. Its pair ordering differs from the crown-template indexing; the recorded mapping is [0,4,1,2,3].

## Completed exact rational complement case 0

For all five core-pair weights at most 11/50, the exact tree has 1,883 exhaustive linear splits, 1,612 mixed polynomial certificate leaves, 272 linear contradiction leaves, and no pending branches. The independent verifier expands the endpoint energy from the actual 28 graph edges and checks every rational identity, strict implication, and path context. Final tree SHA256: `f4e72b66e75c05f080fb7dddae8167b6f9ecd2a1a8c6f822f507aa20f8e73380`. The complete evidence archive, including all original exact leaf data and verification scripts, is split losslessly into the seven files recorded in the manifest.

`support/CertificateTree.lean` independently establishes soundness of the generic binary tree, weak/strict linear contexts, exact Farkas closure, and leaf-checker composition. This generic Lean theorem has not yet been instantiated on the whole case0 tree. The full H2 still has one unresolved solver, and no submission is asserted.

The reference compact checker passed eight nonidentical certificate fixtures with only `propext`; the batch took 84.61 seconds. A faster sound evaluator and smaller structural covers are being developed so the final proof meets both the checker timeout and source size cap.

## Single-pattern cells and fast exact coefficient checks

Complement cells 18 and 19 each close with one structural pattern and exact Farkas implications. Their full exact trees and independent receipts are recorded. For cell 19, the isolated vertices are {p3,t0,t3}, and the only edge in the remaining two color classes joins p2 to p4. Exact inequalities give half capacity and isolated mass at least 11/50. Direct Lean instantiations are being checked separately.

`support/PackedRadix.lean` proves the signed-integer packing and no-carry theorem for fast coefficient checks. Every dictionary value is tied to its actual coefficient vector, and an explicit bound rules out carry or borrow before radix digits are used to infer nonnegativity. The generic soundness proof compiled with the standard axioms; this is not yet a kernel verification of a complete data tree.

### Normalized half candidates and packed quadratic checks

Lean 4.33.1 checked NormalizedTemplateCore, SidonPacking and FastPacked, with unchanged sources and exit zero. The first supplies a half-weight witness whenever its two inequalities hold. The packed modules prove generic arithmetic implications; no concrete case or full H2 is asserted by these checks. The quiet hourly recovery watch is enabled.

### Cell 0: four splits and five affine certificates

The 1,612 endpoint leaves of the original cover can be replaced by five certificates on four exhaustive binary splits. Replayed the portable 138,889-byte packet from scratch with standard-library exact rational arithmetic: 71 positively weighted policies, 1,846 row bounds, 923 column-sum identities, and 384 nonnegative generator terms. The verifier expands the 28 graph edges directly and checks all 91 coefficients per leaf. This is an exact external proof of one conditional cell; the packet has not yet been checked by Lean.

### Affine selector soundness in Lean

Lean checked doubled_mass, half_of_margin, and half_of_mixture. Any positive finite mixture suffices; the integer mixing weights need no common normalization. The generic lemma does not by itself verify a concrete packet.

### Cell 17 closes in 63 nodes

The checked tree has 31 exhaustive splits, 13 quadratic leaves, 14 structural pattern leaves and five linear contradictions. The portable archive includes all four smaller exact cells (2, 17, 18 and 19), referenced leaf data and verification receipts. Together with cell 0, five of the 32 complementary regions now have completely replayed external arithmetic proofs. This is not an upstream checker verdict.

### Five direct affine cell certificates

Independent exact checks close cells 10, 16, 17, 26, and 27 at their roots, using 16, 9, 5, 13, and 9 positive selectors respectively. Cell 17 also retains its distinct endpoint-tree proof. Nine unique outer cells now have a replayed rational proof. Concrete kernel instantiation is separate.

### Integer energy and concrete structural bounds

The kernel checked the affine energy pullback and the weighted integer margin theorem, along with the explicit short linear certificates and energy cap used in cells 18 and 19. The concrete upstream graph wrappers remain separate.

### Checked row certificate interface

Lean verified the integer row and policy checker. Each lower and upper bound uses a separate sparse nonnegative linear combination, with its own cleared denominator, so the final check does not rely on floating-point linear programming.

### Cell 17 capacity and cell 11 external closure

The kernel checked the exact five-policy row data for cell 17: all 130 lower/upper inequalities and 65 column equations. FlatTransport proves that a witness preserves its ordered cost under the graph indexing equivalence. Cell 11 now has an independently replayed two-leaf external proof; all seven affine packets have a separately decoded and replayed sparse binary form.

### Factored concrete energy check

The first monolithic cell 17 coefficient check was killed (signal 9, no Lean verdict). The replacement is justified by the checked FactorPullback theorem: verify the neighbor matrix and the remaining product separately for each policy, then compare the smaller residual. The two generators are saved so the concrete source can be reconstructed from its independently verified packet.

### Stronger outer split and sparse affine policy decoder

The kernel checked an exhaustive split that retains pair mass at least 11/50 on every true bit as well as available support at most 1/2. Forgetting the extra inequality returns exactly the earlier branch. It also checked a total Lean decoder for the shared signed-vector and row-policy format; concrete byte strings remain independently checked before use.

### Concrete cell 17 quadratic inequality passes the Lean kernel

The factored run finished in 180 seconds on the pinned toolchain, exit zero, with empty stderr and only the three standard axioms. It checks ten concrete integer matrix tables, all 91 symmetric residual coefficients, 75 nonnegative products and eleven squares. This and the separately checked row capacities supply both mathematical inputs for the cell 17 sparse half.

### Complete concrete cell 17 witness and verified decoder fixture

Cell17Flat now combines the independently checked energy and capacities into a sparse-half existence theorem without policy or energy premises: its inputs are only the indexed weights, their unit mass, nonnegativity, and the 43 listed region forms. The canonical graph/form interface is separate. The independent 25-byte fixture also passes the Lean reader and row checker.

### Canonical graph indexing and eight shared-crown regions

All indexed endpoint, indicator, neighbor and edge sums are now proved exact for the canonical graph, including the endpoint-margin theorem. Eight strengthened regions (2, 3, 10, 16, 17, 18, 19, 26) have separate externally checked short proofs using a single common graph support; their nine unique sparse linear certificates fit in 182 binary bytes. The portable archive contains the full independent arithmetic and graph replay.

### Twenty-one replayed outer cells and shared kernel proof

The updated portable delivery contains 21 distinct affine covers on the canonical threshold partition. Its source packets, compact integers, and exact independent decoding receipts reproduce 25 quadratic leaves in 49,296 raw bytes. Eleven cells remain open in this delivery. The generic proof connecting every needed integer check to an actual sparse half now passes Lean (source AffineLeafProgram).

### Cell 29 and residual propagation

A complete 9-leaf affine cover closes strengthened cell 29 in exact arithmetic (8 splits, 99 policies, 2,574 capacity identities). The compressed evidence here includes the source, wire representation, replay checker and both receipts. There are now 22 externally completed regions. Independently audited 32 new linear implications across the eleven residual contexts of the previous sweep: failure of a sparse half forces the other crown inequality to be strictly false when one threshold is known. These implications alone close no region. Fresh quote-exact upstream filing check returned no matching open PR.

### Exact affine case completion: 1, 20

Cell 1: 1 exhaustive splits, 2 quadratic leaves, 44 positive selectors, and 1144 checked row implications. Binary packet size 7175 bytes.
Cell 20: 6 exhaustive splits, 7 quadratic leaves, 59 positive selectors, and 1534 checked row implications. Binary packet size 18436 bytes.

Reran wire decoding and the independent arithmetic verifier for every listed cell. The full H2 has 24 of 32 outer regions covered externally. No final upstream verdict is implied.

### Exact affine case completion: 9

Cell 9: 4 exhaustive splits, 5 quadratic leaves, 52 positive selectors, and 1352 checked row implications. Binary packet size 8116 bytes.

Reran wire decoding and the independent arithmetic verifier for every listed cell. The full H2 has 25 of 32 outer regions covered externally. No final upstream verdict is implied.

### Exact positive branches and graph transport

Lean verified all five crown patterns and their sufficient mass theorem. It separately proved the flat graph agrees with the upstream graph on every pair and transports sparse halves exactly. These are the canonical interfaces needed to apply the numerical cases; they do not presuppose an unproved graph equivalence.

### Exact affine case completion: 24

Cell 24: 1 exhaustive splits, 2 quadratic leaves, 38 positive selectors, and 988 checked row implications. Binary packet size 11725 bytes.

Reran wire decoding and the independent arithmetic verifier for every listed cell. The full H2 has 26 of 32 outer regions covered externally. No final upstream verdict is implied.

### Exact affine case completion: 5

Cell 5: 2 exhaustive splits, 3 quadratic leaves, 61 positive selectors, and 1586 checked row implications. Binary packet size 11855 bytes.

Reran wire decoding and the independent arithmetic verifier for every listed cell. The full H2 has 27 of 32 outer regions covered externally. No final upstream verdict is implied.

### New external regions and compact quadratic checking

Cells 5 and 24 each passed fresh decoding and exact replay. Together with the previous cells this gives 27 of 32. The kernel independently checked the packed integer evaluation formula, its coefficient bounds, and the one-mask nonnegativity theorem; a concrete comparison is still measured separately. A second verified polynomial identity converts a single rational tangent inequality into the greedy cost bound.

### Two full canonical regions checked

The broad regions 18 and 19 now have a kernel-checked sparse-half proof using one support and only their four shared inequalities. The exact source of this worker diagnostic has six progress markers; a separate marker-free canonical assembly is under verification for production. CanonicalForms independently checks all 494 coefficients and the 38 strictness flags against upstream admissibility. The cell 17 one-mask arithmetic took 84.151 seconds here, versus 180 seconds for the factored pilot. This does not establish the full submission runtime.

### Exact affine case completion: 13, 20, 29

Cell 13: 3 exhaustive splits, 4 quadratic leaves, 75 positive selectors, and 1950 checked row implications. Binary packet size 19042 bytes.
Cell 20: 2 exhaustive splits, 3 quadratic leaves, 31 positive selectors, and 806 checked row implications. Binary packet size 9365 bytes.
Cell 29: 1 exhaustive splits, 2 quadratic leaves, 37 positive selectors, and 962 checked row implications. Binary packet size 16142 bytes.

Reran wire decoding and the independent arithmetic verifier for every listed cell. The full H2 has 28 of 32 outer regions covered externally. No final upstream verdict is implied.

### Exact affine case completion: 28

Cell 28: 13 exhaustive splits, 14 quadratic leaves, 309 positive selectors, and 8034 checked row implications. Binary packet size 71271 bytes.

Reran wire decoding and the independent arithmetic verifier for every listed cell. The full H2 has 29 of 32 outer regions covered externally. No final upstream verdict is implied.

### Exact coverage 29/32 and two Lean adapter receipts

Exact replay closed cell 13 with four leaves and cell 28 with fourteen. Cells 20 and 29 have smaller verified replacement certificates. Remaining outer cells: 4, 8 and 12. The full upstream proof is not yet complete. The packed affine energy adapter and the endpoint graph adapter passed the pinned kernel on the standard axiom set.

### Exact affine case completion: 4

Cell 4: 10 exhaustive splits, 11 quadratic leaves, 177 positive selectors, and 4602 checked row implications. Binary packet size 44962 bytes.

Reran wire decoding and the independent arithmetic verifier for every listed cell. The full H2 has 30 of 32 outer regions covered externally. No final upstream verdict is implied.

### A thirtieth rational region and a full packed arithmetic leaf

Cell 4 now has an exhaustive eleven-leaf rational certificate. The remaining external cases are 8 and 12. Cell17PackedFull passed the pinned Lean kernel on standard axioms; it uses the packed residual with the actual capacities and guard, with no expanded energy tables. The canonical production build for regions 18 and 19 separately exited zero.

### The kernel has checked the top-level reduction

CanonicalRegions proves the exact upstream H2 from all strengthened complementary cells, plus the canonical evaluation of each outer row. Its only diagnostic is a module documentation style warning. AffineClosure proves that both encoded contradiction tags are valid and that a signed split preserves the context, including the strictness of reused rows.

### Exact affine case completion: 8

Cell 8: 8 exhaustive splits, 9 quadratic leaves, 181 positive selectors, and 4706 checked row implications. Binary packet size 30884 bytes.

Reran wire decoding and the independent arithmetic verifier for every listed cell. The full H2 has 31 of 32 outer regions covered externally. No final upstream verdict is implied.

### Thirty-one external regions and an actual compressed policy pilot

Cell 8 cleared nine quadratic leaves and 4706 row implications, leaving only outer cell 12 outside the exact rational cover. Lean checked all five real compressed policy frames from the cell 17 pilot. The wire-level strict closure example also passed. These are intermediate receipts; the exact H2 proof remains open.

### Exact affine case completion: 12

Cell 12: 24 exhaustive splits, 25 quadratic leaves, 510 positive selectors, and 13260 checked row implications. Binary packet size 142624 bytes.

Reran wire decoding and the independent arithmetic verifier for every listed cell. The full H2 has 32 of 32 outer regions covered externally. No final upstream verdict is implied.

### Exhaustive exact arithmetic coverage of the entire strengthened family

The last external case, cell 12, passed independent exact rational replay and binary reconstruction: 24 splits, 25 leaves, 510 positive policies, 13260 row implications. Every one of the 32 complementary regions now has a mathematical certificate. The kernel-checked canonical reduction makes the remaining task explicit: full formal certificate replay, clean upstream checker, and submission. Status remains IN_PROGRESS.

### Immutable all-region replay and modular Lean generation

The independent isolated replay passed all 32 cells (105 leaves and 1582 selectors on the uniform route). The recommended mix uses eight structural regions and 97 affine leaves with 1560 selectors. The archive SHA256 is 9478432ddfab0d1d8d708779ff1a00265edb10a08a9e113559c40215cbd08278. Generated 97 modular leaf proofs and 24 context and composition pairs; these generated sources are not yet verified as a whole. CompactAffineLeaf and AffineWireTree are kernel-verified. The four-child submission fallback uses adjacent pair thresholds with four disjoint strata, since 927769 bytes of numerical proof modules exceed the single-file limit.

### Four submission strata and diagonal row specialization

A lint-clean four-way reduction preserves the exact original statement; proposed child routing uses the actual decisions so equality is assigned consistently. The largest generated numerical child body is 342051 bytes before its shared lemmas. The new checked row rule handles 15963 of 20280 row shapes with one scalar comparison. The remaining 4317 general rows keep complete integer certificates. Official reduction and concrete numerical-leaf checks are tracked separately.

### Five concrete submission files pass official lint

The revised independent all-cell exact replay reduced the mixed plan from 1560 to 1225 selectors. All four complete generated Lean proof candidate files now pass unmodified official lint: 389388, 333637, 259579, 418915 bytes. The parent reduction also passes lint. Store these five sources for reproducibility, not publication: full official kernel verdicts are pending. Region 11 now has a concrete compressed flat theorem without placeholders.

### Eight canonical regions and reduced complete submission candidate

The pinned Lean kernel accepted all eight shared crown regions directly from the canonical graph assumptions. The current exact corpus needs 929 affine policies and eight shared crown certificates. Independent full arithmetic replay passed. The v3 four child candidates are 349827, 289262, 229355, 398187 bytes and pass upstream lint. Kernel receipt coverage has also advanced in the affine branch. No upstream positive proof or merge is claimed.

### Independent official runner matrix for the frozen five-file batch

The workflow runs only on this worker branch and only when its verifier inputs change. Its five independent read-only jobs verify the exact pinned archive and dependencies, invoke the unmodified upstream lint/checker, and retain the actual output and exit code. This is an engineering verification job, not an upstream submission. Current canonical eight-case source checked cleanly without warnings under the single permitted import. StrongContext and the second, broader proof of case 17 also passed.

### Official upstream verifier accepted the parent reduction

Unmodified tools/check.sh returned accepted, exit zero, for the four-way reduction on the canonical H2 target, source SHA 97c0641b4641363f839e3c34c8413d240203676da76c5b5e5c9c231cbf052695. The local run took 1392.97 seconds and reported precisely the three standard axioms. Five independent Actions jobs on the worker branch now check the frozen parent and positives. A single accepted reduction does not establish the parent: all four positive witnesses and their verdicts are still required. Region 9 also has a complete pinned Lean receipt.

### Independent original-checker parent receipt and reproducible argument

GitHub run 47313614056 independently accepted the exact same parent SHA. All four positive jobs entered the official checker. The mathematical note explains the ordered energy, case partition, exact positive affine mixtures, and distinction between arithmetic replay and completed Lean verification. A fresh read of upstream main a3677baeb59f8eced9b539e599b1da9cd968e2f0 confirmed identical check.sh, lint.py, axiom guard, staging tool, and prerequsite blob. No upstream PR was created.

### Whole-region Lean receipts: 22 regions now covered at the witness level

In addition to the eight canonical crown regions, the complete arithmetic root contexts of 6, 7, 8, 9, 11, 14, 15, 21, 22, 23, 25, 27, 30, and 31 now have checked Lean witnesses. Nine of these were verified in a single grouped source, with each theorem individually audited; the 100-policy cell 8 passed separately. The canonical transfer and official positive files remain separately tracked.

### Twenty-six checked root witnesses and independent original H2 attempt

Eight crown cases and eighteen other arithmetic roots have zero-exit receipts. All four exact child routers now pass Lean. The frozen direct proof of the original H2 fits the positive file size limit, passes official lint and independently reproduces 9464 coefficient checks. It is not yet officially accepted. Start direct and repaired four-stratum original checkers against fresh upstream a3677bae. The earlier H3 verdict revealed the whole-row transfer and fin_cases interval obligations; their exact fixes are in the frozen candidates. No upstream PR or completed H2 is claimed.

### Actual kernel receipts for the compact crown dispatch and region four

Region four adds the 27th distinct root witness; its eleven leaves passed in 286.45 seconds. The compact crown dispatcher itself passed with standard axioms, as did the repaired finite interval proof. The original four child verdicts are retained beside the improved sources to make the precise failure and repair auditable. Independent Actions are active on the exact original theorem and corrected five-file batch.
