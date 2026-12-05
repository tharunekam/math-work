# Erdős 241: checked structural and interval helper milestone

## Root target remains open

The full asymptotic target is still unproved. `ProofSkeleton.lean` contains one explicit `sorry` and is excluded from development checker requests. The worker remains `IN_PROGRESS`; `official_checked=false`. There is no submission PR, no upstream merge, and no `READY_FOR_PUBLISH` claim.

## Latest clean development result: 55 modules, 380 declarations

[Run 47445704265](https://github.com/tharunekam/math-work/actions/runs/47445704265) completed successfully on 2026-12-04T23:27:58Z for exact source `ff236c248e8346265e4d7c42cffc19a2024584fd`. All 55 requested modules compiled with empty logs, all 380 named declarations passed the standard-axiom audit, and all 111 recorded commands exited zero: 55 compiles, 55 axiom checks, and the pinned definition-only upstream build. Every archived source hash matches the request and receipt; an independent source-token scan found zero `sorry`, `admit`, custom `axiom`, `unsafe` or `partial` tokens outside comments and strings in those 55 modules. The root skeleton is not one of them.

The [original receipt](checks/run-47445704265/artifact/development-receipt.json), [339 original artifact text files](checks/run-47445704265/artifact/), and [GitHub artifact provenance](checks/run-47445704265/provenance.json) are preserved unchanged. Receipt SHA256: `bced171c3333c373630bc35334b96b09cef5e27589364d1fc231ea01d6f8daef`. ZIP SHA256: `78ab40f1dcae059bde9d05d71934bf1116185b936e15f69c856d4682cdc341bf`. Toolchain: Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release); FormalConjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The allowed transitive axioms were only `propext`, `Classical.choice` and `Quot.sound`.

Notable exact finite conclusions:

- For an integer B3 set of size m≥6 and nonzero shift t, the ordered shifted sixth-energy satisfies E6(A,t) < (2−1/5000)m³ + 67m². The signed triple image S=A+A−A also satisfies |S \\ (S+t)| > m³/20000 − 73m²/4 + m.
- In an odd-order finite abelian group, any B3 subset of cardinality at least two misses some group element in A+A−A. In any finite abelian group, the number of characters of order dividing two (including the principal character), times |A|, is at most the group order.
- With A in a real interval [L,U] of positive length, the balanced nonzero sixth-energy and the four-positive/two-negative count have the respective explicit pair-kernel upper bounds with quadratic remainders 18m² and 28m². Their exact definitions and hypotheses are in W34DenseEnergy and W34FourTwoInterval.

These are helper results, not the coefficient-one asymptotic for f(N,3). The worker remains IN_PROGRESS, official_checked=false, with one excluded placeholder and no upstream PR. The previous fully clean 114-declaration source and all intermediate partial/failed receipts remain preserved. The checkpoint descriptions following this section are historical; this section and STATE.latest_development_check give the current verified scope.

## Earlier clean 114-declaration baseline

Source commit for this earlier baseline: `fac77e3b29c9f8c4c8a709d546b297b212020981`.

[Run 47418474784](https://github.com/tharunekam/math-work/actions/runs/47418474784) completed successfully on 2026-12-04 at 20:29:10 UTC. Its exact original [development receipt](checks/run-47418474784/artifact/development-receipt.json), [invocation records and logs](checks/run-47418474784/artifact/), and [artifact provenance](checks/run-47418474784/provenance.json) are preserved alongside this packet. The original [GitHub artifact](https://github.com/tharunekam/math-work/actions/runs/47418474784/artifacts/15884254421) contains the same 102 text members.

All 16 modules compiled, all 114 requested declarations passed the standard-axiom audit, and all 32 recorded Lean invocations exited zero. Every compile log is empty; there are zero style warnings. Audited axioms are limited to `propext`, `Classical.choice`, and `Quot.sound`. All 16 checked sources contain no `sorry`, `admit`, custom `axiom`, `unsafe`, or `partial` tokens outside comments and strings.

| Module | Audited declarations |
| --- | ---: |
| W34Signed | 5 |
| W34Affine | 10 |
| W34SignedCount | 10 |
| W34Difference | 8 |
| W34WeightedInterval | 5 |
| W34SignedFiber | 7 |
| W34SignedSupport | 5 |
| W34R4Interval | 16 |
| W34R4Rigidity | 6 |
| W34Deficit | 5 |
| W34R4Sharp | 5 |
| W34Maximum | 10 |
| W34R4Difference | 9 |
| W34Energy | 8 |
| W34EnergyNormalize | 4 |
| W34ModularAlgebra | 1 |
| **Total** | **114** |

The new ModularAlgebra declaration is a conditional real-algebra implication. It assumes its displayed smoothing inequality; the checker does not establish that analytic premise for B3 sets.

The runtime is Lean 4.33.1, FormalConjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Receipt SHA256: `14b64616652b9d96d840e911bf9358918d421a05b35f3729da439573cf1619c2`. ZIP SHA256: `320cad29b189cb50d98830909796783c9fa280437a6dab2746ff80b23dc8b620`.

The separate clean 113-declaration milestone at source `2472a3fee92da4b7940c5c5b6bb548fa47eb4d22` remains preserved in [run 47417105044's receipt](checks/run-47417105044/artifact/development-receipt.json) and STATE's `previous_clean_development_check`. Earlier complete and failed receipts remain in their original run directories. A new 119-declaration development request is pending, as detailed below; the verified scope in this section remains the clean 114-declaration milestone. The full official upstream checker has not been run.

## Mathematical scope and remaining gap

The checked helper chain uses the repeated-multiset B3 condition. It proves affine invariance and padding, signed-triple uniqueness, the exact nondegenerate signed-image count k²(k−1)/2, its disjointness from A, and the full signed-image count k²(k−1)/2+k. For A⊆[1,N], the elementary support bound is k²(k−1)/2+k≤3N−2.

The exact signed-sum count is the classical formalization target from Bravo, Ruiz and Trujillo (2012), Theorem 3: https://revistas.unal.edu.co/index.php/recolma/article/download/31840/31872/116356 . It does not establish the root asymptotic.

The difference-intersection identity D∩(D+(a−b))=(a−A)∪(A−b), with overlap {0,a−b} for distinct a,b∈A, gives cardinality 2k−2. Related B3 difference geometry appears in §3.1 of https://people.maths.ox.ac.uk/savery/Papers/inducedinduced.pdf .

For an off-difference shift t∉A−A and A⊆[L,U], the checked representation bound is (2(U−L)+|t|) r4(A,t)≤4|A|(U−L). Singleton-fiber rigidity and deficit identities also give the exact finite correction r4(A,t)≤2|A|−2, interpreted with natural subtraction when A is empty.

The Maximum module now proves finite candidate-maximizer existence and monotonicity, together with the elementary bound for the upstream defining expression. The R4Difference module proves R4(0)=2m²−m and R4(d)=4m−4 for every nonzero d∈A−A.

The Energy module now proves the subtraction-free identity E6(A,0)+9m²=6m³+4m for m=|A|, including empty and singleton sets. Four EnergyNormalize lemmas also establish the weighted-difference normalization used in the research notes.

The full asymptotic f(N,3)~N^(1/3) remains unresolved. In particular, these interval and finite correction lemmas do not yet produce the required asymptotic upper-bound coefficient 1. The next research step is an argument combining shifts or using additional structure to close that gap, while preserving the exact root theorem.

## Earlier checked baseline

Run 47403271969 accepted the four initial signed-sum uniqueness declarations. Its original receipts are preserved in checks/run-47403271969, with source commit `8b741929b8d9e078a68ec92c8e10e0089e213c61`. Later failed and partially passing runs remain preserved as diagnostic history.

## Research barriers and finite compatibility checkpoint

[RESEARCH_BARRIERS.md](RESEARCH_BARRIERS.md) records a proof that the limiting triple-convolution cap already implies all of the derived marginal/interval constraints, and an explicit uniform-measure witness feasible at λ=8/3. This is a barrier for that relaxation, not an integer B3 construction. It also records a near-saturation dilation certificate, the concentrated difference-set energy identities, and exact qualifications needed for cyclic reductions.

The exact validation scripts in validation/cyclic-scope-replay.py and validation/joint-certificate-replay.py have passed. The latter enumerates all 314 B3 subsets of {0,…,12}, checks 3,080 represented off-difference shifts and 36 exactly saturated shifts, and verifies the moment and support-cancellation identities. These finite calculations are diagnostics rather than proofs of the infinite claims. Their exact stdout, runtime version, and source hashes are preserved in the adjacent JSON receipts.

The R4 formulas, the subtraction-free sixth-energy identity E6+9m²=6m³+4m, and the difference-normalization identities are now compiler-verified in the 113-declaration milestone. The next research target is joint discrete structure that the marginal profile relaxation discards. The root theorem, status and one-sorry count remain unchanged.

## Discrete spectrum research checkpoint

[RESEARCH_DISCRETE_SPECTRUM.md](RESEARCH_DISCRETE_SPECTRUM.md) records the all-frequency identities, the Boolean indicator constraints, and the exact two-point spectral stability calculation. It distinguishes these from the weaker positive semidefinite graph relaxation, for which an explicit primary-source family has the same limiting moments 1,2,4,8 at cubic coefficient2. Exact symbolic derivations are preserved in validation/spectral-algebra-replay.py and its receipt. These calculations do not close the root gap or replace the missing density argument.

## Joint modular-energy research candidate

[RESEARCH_MODULAR_ENERGY.md](RESEARCH_MODULAR_ENERGY.md) gives a complete written tensorization and smoothing argument with the finite bound Q·E_Q(A)/(N·m)≤2/c_*+60(Qm/N)^(1/4), assuming m≥2 and Qm≤N. It derives a conditional occupancy criterion for coefficient one and identifies why choosing a modulus near m² does not meet the small-error condition. The analytic proof is not yet formalized, and the required occupancy condition for arbitrary B3 sets is not established.

W34ModularAlgebra.quadratic_smoothing_envelope is now compiler-verified in the 114-declaration milestone. It proves only the explicit real-algebra implication used for the constant 60; its analytic premise remains a hypothesis. The written tensorization/smoothing argument and the unresolved occupancy condition are outside this Lean receipt's scope. The separate clean 113-declaration pass remains preserved.

The [analytic review log](audits/modular-energy-review.md) records two statement corrections in the written note: the fixed-profile corollary requires N_j→∞, and the variational competitor must be supported on [0,1]. These note corrections do not change the compiled Lean source or establish the root asymptotic.

A bounded upstream PR refresh is preserved in [the audit record](audits/upstream-pr-audit-20261204T201813Z.json). It found no new actionable source changes in its stated search/direct-check scope and left existing owners and filings untouched.

## Completed written review and shifted-energy probe

The [final independent modular-energy review](audits/modular-energy-review-final.md) found no remaining substantive gap in the corrected written argument. Its two minor kernel qualifications are now explicit in the research note. The accompanying exact BigInt replay and receipt preserve 19,200 smoothing cases, 4,800 occupancy cases, 8,280 modular-Sidon cases, and 5,440 rational periodization samples, with zero failures. The numerical tensor lower check uses only the universal constant 1/2; it does not certify the unknown optimal c_*. This remains a written analysis result, outside the Lean receipt.

[RESEARCH_SHIFTED_ENERGY.md](RESEARCH_SHIFTED_ENERGY.md) derives the finite bound E6(d)+17m≤2m³+6m²+10 for nonzero d∈A−A from the checked component lemmas. Its assembly is now a proof-complete candidate in W34EnergyDifference, pending hosted verification. An exact replay of fourteen sparse-family examples is preserved in validation/energy6-on-difference-probe.py and the adjacent receipt. Those examples do not settle the stronger leading-coefficient-one question.

The root theorem remains open with one explicit placeholder in its excluded skeleton. The latest passing Lean scope is still the 16 modules and 114 declarations recorded above.

## Pending upstream-definition and shifted-energy check

Request prepared at 2026-12-04T20:52:54Z. The requested scope is 18 modules and 119 declarations: the clean 114-declaration baseline plus three W34EnergyDifference declarations and two W34UpstreamBridge declarations. Neither new module is claimed as checked until its exact hosted run passes.

W34EnergyDifference assembles the retained-difference count and the finite bound E6(d)+17m≤2m³+6m²+10 for nonzero d∈A−A with m≥2. W34UpstreamBridge imports the actual pinned Erdos241.f definition, identifies it definitionally with W34Maximum.maxCard, and transfers the checked elementary support bound to that upstream definition. It does not use any admitted upstream theorem.

The driver now performs the fixed prerequisite command `lake --wfail build 'FormalConjectures.ErdosProblems.«241»'` when W34UpstreamBridge is requested. The prerequisite's exact source, build log, invocation and compiled-module hash are included in the development receipt. The pinned upstream statement library contains existing conjecture stubs; building it supplies definitions and is not a verification of those conjectures. Both new bridge theorems must still pass the unchanged transitive axiom audit, which permits only propext, Classical.choice and Quot.sound and rejects sorryAx. Workflow permissions, runtime pins and all research-module checks are unchanged.

The root remains IN_PROGRESS with one explicit placeholder in its excluded skeleton, official_checked=false and no submission PR. The analytic premise and the coefficient-one asymptotic remain unresolved.

## Signed-packing gap and two precise relaxation barriers

[RESEARCH_SIGNED_PACKING_GAP.md](RESEARCH_SIGNED_PACKING_GAP.md) gives a written proof that for integer B3 sets, m≥6 and nonzero integer t, E6(t)≤(2−1/5000)m³+67m². It uses mixed signed-triple packing, removal of high-deficit labels, and a covariance contradiction on the retained labels. The independent mathematical audit found no substantive correction needed. This is not yet a Lean theorem, does not extend by the same argument to modular equality, and does not establish the original asymptotic.

[RESEARCH_SIGNED_PACKING_BARRIER.md](RESEARCH_SIGNED_PACKING_BARRIER.md) shows that the single-fiber packing hypotheses alone allow integral families with ordered mass at least (22/15−o(1))m³. The construction uses arithmetic-progression labels, all twenty signed triples per block, and a primary hypergraph edge-coloring theorem with its hypotheses checked explicitly. The progression is not B3. This rules out obtaining coefficient one from that abstract packing information alone; it does not refute the stronger B3 question.

[RESEARCH_CRITICAL_MODULUS_MODELS.md](RESEARCH_CRITICAL_MODULUS_MODELS.md) gives a probabilistic model simultaneously meeting the projected second/fourth residue moments at any prescribed finite or countable collection of critical scales. It states the scope of the diagonal argument and does not assert uniformity over adaptively selected moduli. These models are not B3 and do not satisfy the exact sixth-energy identity.

The direct-import development run [47423126105](https://github.com/tharunekam/math-work/actions/runs/47423126105) built the pinned upstream definition module successfully and rechecked the original114 declarations. The new request needs two narrow repairs: explicit assembly of the EnergyDifference sum inequalities and module docstrings for the bridge and generated axiom-audit file. The bridge's printed transitive axioms were exactly the three allowed standard axioms; the strict receipt correctly rejected the extra linter output. The latest fully clean receipt remains the114-declaration result until a clean rerun completes.

## Corrected 119-declaration request and original diagnostics

At 2026-12-04T21:02:58Z, the two diagnosed repairs were checkpointed: W34EnergyDifference now assembles its filtered-sum bounds with an explicit calc proof; W34UpstreamBridge and generated axiom-audit files have module docstrings. The audit parser, permitted axioms, runtime pins and workflow permissions are unchanged. The corrected 18-module / 119-declaration request is pending; the latest fully verified scope remains the clean 114-declaration milestone.

All 114 original text members from failed [run 47423126105](https://github.com/tharunekam/math-work/actions/runs/47423126105), including its exact [receipt](checks/run-47423126105/artifact/development-receipt.json), [source/compiler diagnostics](checks/run-47423126105/artifact/), pinned prerequisite build and [provenance](checks/run-47423126105/provenance.json), are preserved byte-for-byte. Its fixed upstream-module build exited zero in 112.27 seconds. Its baseline 114 declarations passed; the bridge compiled and printed only standard axioms, but the strict audit rejected the intervening warning. The failed receipt remains failed and has not been edited.

The completed [signed-packing independent review](audits/signed-packing-review.md), [exact replay](audits/signed-packing-replay.js), and [replay receipt](audits/signed-packing-replay-receipt.json) are preserved with this checkpoint. They concern the written packing result and do not expand the current Lean-verified scope or settle the root asymptotic.

## Clean direct-definition bridge and pending packing candidates

Run [47424799688](https://github.com/tharunekam/math-work/actions/runs/47424799688) accepted 17 modules and 116 declarations with empty passing compile logs. In particular, both W34UpstreamBridge theorems now compile cleanly and pass the strict standard-axiom audit against the actual pinned Erdos241.f definition. The complete 119-declaration request remains failed solely because one EnergyDifference addition lemma placed a common summand on the opposite side. All 114 original artifact members, its exact [receipt](checks/run-47424799688/artifact/development-receipt.json), and [provenance](checks/run-47424799688/provenance.json) are preserved unchanged. STATE records this as a partial milestone separately from the last fully successful 114-declaration run.

At 2026-12-04T21:12:33Z, that single addition step was corrected using add_le_add and le_rfl. The new request also adds four proof-complete candidates: SignedPacking (3 declarations), Covariance (8), MixedTriples (10), and PackingFamily (7). The requested total is 22 modules and 147 declarations; none of these four candidates is yet claimed as Lean-verified.

The candidates formalize signed-block intersection rigidity, the abstract covariance contradiction with explicit hypotheses, the mixed signed-atom universe and 18-atom block count, and the disjoint family/deficit counting identities. The covariance theorem retains its row, incidence, mean, test-vector and common-dot hypotheses. Pruning and the assembly connecting an arbitrary B3 set to those hypotheses remain pending. These candidates do not establish the full signed-packing bound or the original coefficient-one asymptotic.

The root remains IN_PROGRESS with one excluded explicit placeholder, official_checked=false, and no submission PR. The driver, pins, axiom allowlist and strict audit parser are unchanged in this checkpoint.

## Checked energy bound and pending 174-declaration assembly

Run [47426397797](https://github.com/tharunekam/math-work/actions/runs/47426397797) accepted all 18 baseline modules and 119 declarations, including the corrected EnergyDifference bound and the direct upstream-definition bridge. All passing compile logs are empty and all accepted declarations use only the three standard axioms. The overall 147-declaration request failed on SignedPacking cross-sum elaboration and a Covariance double-sum ordering goal; MixedTriples and PackingFamily were blocked by those missing compiled dependencies. All 129 original artifact members, its exact [receipt](checks/run-47426397797/artifact/development-receipt.json), and [provenance](checks/run-47426397797/provenance.json) are preserved unchanged. This is a 119-declaration partial milestone, separate from the last fully successful 114-declaration request.

At 2026-12-04T21:23:57Z, the SignedPacking and Covariance elaboration repairs were checkpointed. Four further proof-complete candidates are added: Pruning (10 declarations), PairIncidence (5), IncidenceBasic (2), and DoubleSigned (10). The request now contains 26 modules and 174 declarations. The new modules and repaired packing chain remain unverified until the exact hosted run passes.

The [double-signed research note](RESEARCH_DOUBLE_SIGNED.md) records the proposed finite doubled-image/fiber core and the separately written spatial/Fourier identities, with their normalizations and limitations. It does not claim a new density bound or completion of the root asymptotic. DoubleSigned's ten requested theorems concern the finite natural/integer core only; the Fourier identities remain outside this Lean request.

The full covariance/pruning/B3 incidence assembly is still incomplete. The original root target remains IN_PROGRESS with one explicit placeholder in its excluded skeleton, official_checked=false, no submission PR and no upstream merge. Runtime pins, workflow and axiom auditing are unchanged.

## Accepted covariance core and pending 230-declaration check

Run [47428336871](https://github.com/tharunekam/math-work/actions/runs/47428336871) accepted 19 modules and 127 declarations, now including all eight Covariance theorems. Every passing compile log is empty and the unchanged audit accepts only the three standard axioms. The covariance contradiction retains its explicit structural hypotheses; acceptance of that conditional core does not establish its application to an arbitrary B3 set.

The overall 174-declaration request failed on one SignedPacking residual-sum normalization and two DoubleSigned Set/Finset product-coercion errors. Five other modules had only missing-import failures. All 144 original artifact members, the exact [receipt](checks/run-47428336871/artifact/development-receipt.json), and [provenance](checks/run-47428336871/provenance.json) are preserved byte-for-byte and remain labeled as a failed request with a clean 127-declaration partial scope.

At 2026-12-04T21:35:00Z, those two source corrections were checkpointed. Six additional proof-complete candidates are added in dependency order: CoordinateIncidence (15 declarations), SignedPairCounts (13), SignedPairCapacity (4), PackingNumerics (8), PackingDeficits (10), and ConcretePruning (6). The requested scope is now 32 modules and 230 declarations. The new and previously blocked candidates remain unverified until their exact hosted run passes.

The candidate chain counts signed coordinate and pair incidences, derives concrete pair capacities and pruning estimates, and supplies the numerical and deficit identities used by the written packing argument. Complete concrete B3-to-covariance assembly, the full signed-packing conclusion and the original coefficient-one asymptotic remain open. The worker is IN_PROGRESS with one excluded root placeholder, official_checked=false, no PR and no upstream merge. Runtime pins, workflow and strict axiom auditing are unchanged.

## Accepted doubled-image geometry and complete finite energy-gap candidate

Run [47430116668](https://github.com/tharunekam/math-work/actions/runs/47430116668) accepted 21 modules and 140 declarations, including all three SignedPacking rigidity theorems and all ten DoubleSigned theorems. Every passing compile log is empty and all accepted declarations use only the three standard axioms. The run completed on 2026-12-04 at 21:41:18 UTC; its checker step took from 21:37:01 to 21:41:14, without a timeout. Collection resumed after an agent interruption.

The overall 230-declaration request failed on two direct elaboration issues: an explicit argument supplied to an implicit MixedTriples theorem and a strict-positivity term supplied where the PackingNumerics ordered-field step expected a weak inequality. Nine other modules had only missing-import failures. All 168 original artifact members, the exact [receipt](checks/run-47430116668/artifact/development-receipt.json), and [provenance](checks/run-47430116668/provenance.json) are preserved unchanged. The accepted 140 declarations are a partial milestone, separate from the last fully successful 114-declaration request.

At 2026-12-04T21:58:46Z, both direct fixes were checkpointed, together with nine additional proof-complete candidate modules: PairDeficits (11 declarations), PackingVectors (15), PackingGap (8), TripleOrderings (10), SixCoordinates (10), RepeatedExceptions (6), CrossExceptions (5), SixFiberCover (4), and EnergyGap (2). Exact source hashes, declaration extraction and dependency ordering were checked. The requested scope is 41 modules and 301 declarations; the complete candidate chain remains unverified until its exact hosted run passes.

The final proposed finite helper states, for a repeated-multiset B3 set A with m=|A|≥6 and nonzero integer t, E6(A,t)<(2−1/5000)m³+67m², together with the non-strict consequence. Its proof candidate uses the actual block-deficit threshold and explicit covers of all repeated-coordinate exceptions. It is not the original coefficient-one asymptotic, and no completion claim is made for either theorem before compiler acceptance.

The [independent exception/glue review](audits/exception-glue-review.md) is preserved in its original bytes. Its adjacent [provenance](audits/exception-glue-review-provenance.json) records the exact one-line projection normalization added afterward to TripleOrderings, the old and new source hashes, and the unchanged theorem inventory. The original review text has not been rewritten.

The reviewed [continuum-transfer note](RESEARCH_E6_CONTINUUM_TRANSFER.md) is also preserved exactly. Its status is written analysis conditional on the finite input; it explains why the current finite energy gap's continuum transfer is redundant for the interval density problem. It is not a Lean receipt and does not close the root asymptotic.

The worker remains IN_PROGRESS with one explicit placeholder in the excluded root skeleton, official_checked=false, no PR and no upstream merge. All runtime pins, the workflow and strict axiom auditing remain unchanged.

## Original 301-declaration receipt and corrected request

[Run 47433865665](https://github.com/tharunekam/math-work/actions/runs/47433865665) checked source `fa0f2393cb6b1ae500e6ebc2337c996354f69103`. The checker accepted 26 modules and 177 declarations with only the three permitted standard axioms. Compared with the previous 140-declaration result, it newly accepted MixedTriples (10), PackingFamily (7), Pruning (10), IncidenceBasic (2), and PackingNumerics (8). Twenty-five passing compile logs were empty; Pruning had one style warning. The pinned definition-only prerequisite exited zero in 116.561 seconds. The overall run failed on two direct source modules and thirteen dependent imports. The [original receipt](checks/run-47433865665/artifact/development-receipt.json), [complete 210-member artifact](checks/run-47433865665/artifact/), and [provenance](checks/run-47433865665/provenance.json) preserve all diagnostics, sources, commands, and axiom records unchanged.

The corrected 41-module / 301-declaration request supplies the explicit erased finite set in PairIncidence, fixes the three permutation branches and tuple normalization in TripleOrderings, removes its closed-goal tactic, and cleans the Pruning linter warning. It changes no theorem statement or checker rule. Until this exact corrected source is checked, the available partial result is 177 standard-axiom declarations; the last entirely successful request remains the clean 114-declaration receipt above. The finite energy-gap candidate and the original root asymptotic remain unverified. The worker remains IN_PROGRESS with one excluded root placeholder, no submission, and official_checked=false.

## Explicit permutation fibers, branch repairs, and reviewed finite-group research

[Run 47436041512](https://github.com/tharunekam/math-work/actions/runs/47436041512) checked source `ffa41d0d9da68578f73a8e9703c161dc4452e6e7`. It accepted 27 modules and 182 declarations with the standard axiom allowlist. The newly accepted PairIncidence five and TripleOrderings ten declarations have empty compile logs, as do all other passing modules. Pruning's previous ten declarations had passed with a style warning in run 47433865665; the attempted cleanup closed a goal too early and is excluded from this receipt's count. SixCoordinates needed an explicit change from inequality to negated equality. The remaining twelve failures were unavailable dependent imports. The pinned definition-only prerequisite exited zero in 125.617 seconds. The [original receipt](checks/run-47436041512/artifact/development-receipt.json), [all 213 original artifact files](checks/run-47436041512/artifact/), and [provenance](checks/run-47436041512/provenance.json) are preserved byte-for-byte.

The new request fixes both direct errors and adds three W34PerfectRecurrence candidate declarations: a two-step growth lemma, a finite weighted mean, and a conditional perfect-moment obstruction. The resulting 42-module / 304-declaration request is not yet verified. The Lean recurrence module does not contain the Fourier-to-B3 bridge. The latest fully passing request remains the clean 114-declaration receipt; the current partial milestone is 182 declarations. Root status remains IN_PROGRESS, with one excluded placeholder, no official check, and no upstream submission.

These independently reviewed notes concern finite-group or continuum reductions outside the Lean receipt:

- [RESEARCH_TWO_FREQUENCY_GRAM.md](RESEARCH_TWO_FREQUENCY_GRAM.md): Finite odd-group two-frequency Gram reduction and interval localization. Conditional only: the arithmetic input needed for a density improvement is unproved. Git blob `ea42ef58e77bda22956d32d9bf1aae2918fa7eeb`; SHA256 `e3bce3653dddb0396c6171673b372cef5a6399504f91225c31de9f5798573d84`.
- [RESEARCH_UNIFORM_TWO_FREQUENCY_WITNESS.md](RESEARCH_UNIFORM_TWO_FREQUENCY_WITNESS.md): Uniform λ=8/3 countermodel for the truncated interval Gram and integrated quantile caps only. Does not realize all R4 fibers or an arithmetic B3 set. Git blob `1a7318f6993a0d341c4024330e9c6115c5b0331d`; SHA256 `da227b39f84fe897300123fca3748be44330d140f0a37826444595d1b1a8cf83`.
- [RESEARCH_ODD_GROUP_SIGNED_HOLES.md](RESEARCH_ODD_GROUP_SIGNED_HOLES.md): Odd-group exact signed-image noncoverage and, for zero-free spectra including the prime cyclic case, the subleading bound liminf h/m ≥ 1/2. This is an independently reviewed written result, not an integer B3 density improvement. Git blob `6cfc2a8ff8b10bd5c4e9b6a01411b8c9a73758f8`; SHA256 `c5e45791fb548a618f4e0803fe79de7d56f22104b927ce9888badb1b8dab8a38`.

## Exception counts, conditional recurrence, and finite-group candidates

[Run 47437590412](https://github.com/tharunekam/math-work/actions/runs/47437590412) checked source `987d7f3ec1d4e4513b79955578ede7546be27780`. The exact receipt accepted 32 modules and 216 declarations using only the standard axiom allowlist. 31 of the passing compile logs are empty; the others contain 2 style warnings. The pinned upstream definition prerequisite exited zero in 170.349 seconds. The [original receipt](checks/run-47437590412/artifact/development-receipt.json), [all 231 original artifact files](checks/run-47437590412/artifact/), and [provenance](checks/run-47437590412/provenance.json) preserve all outputs and source bytes. Pruning, SixCoordinates, RepeatedExceptions, CrossExceptions and PerfectRecurrence added 34 accepted declarations to the preceding 182. Two unused simp arguments in RepeatedExceptions produced the only passing-module warnings. The request failed in CoordinateIncidence's conditional fiber-cardinality sum, four tag-specific filter rewrites in SignedPairCounts, and the SixFiberCover sum-alias normalization; seven subsequent imports were unavailable.

The corrected sources address all three direct compiler failures and both style warnings. The SignedPairCounts repair supplies two explicit tag-split helper lemmas, bringing its audited count from 13 to 15. Five additional modules contain 40 candidate declarations for the finite group chain: unnormalized Fourier identities (8), spatial signed-triple geometry (17), cyclotomic mode behavior (5), transform identities (7), and the odd-group noncoverage conclusion (3). The last three include a proposed proof that a signed-support hole exists under the stated odd-group hypotheses. None is counted as accepted before the hosted run. The resulting 47-module / 346-declaration request remains unverified until its exact hosted run reports. The latest completely successful request is still the clean 114-declaration result; the latest partial receipt accepted 216. The original root theorem remains IN_PROGRESS with one excluded placeholder, no official check, no PR, and no upstream merge.

The following independently reviewed written results are outside the Lean checker scope:

- [RESEARCH_CONTINUUM_BLOCK_WITNESS.md](RESEARCH_CONTINUUM_BLOCK_WITNESS.md): An exact obstruction for the continuum fractional packing relaxation: the reviewed disintegration and four incidence-marginal factors do not imply an arithmetic B3 realization or root result. Git blob `bde75804509ddc2045fc1e0cb71fe65b2a6a4335`; SHA256 `f3ef27d9c22caa6f50b6e5cede3a8ec4a9f596c68b5bb870fd1fb29d36f07081`.
- [RESEARCH_UNBOUNDED_ODD_GROUP_HOLES.md](RESEARCH_UNBOUNDED_ODD_GROUP_HOLES.md): Qualitative divergence of the signed-image hole count h as the size of an odd-group B3 set grows, with no rate or leading density improvement. The final wording records U ∩ K_j explicitly. Git blob `008e4640beb25eb01d89fa66ec20ba8f21c491ec`; SHA256 `3cf97c39d6ad67a935a88758830c4da223f43c545014c8443366b3a9fbc1ec66`.
- [RESEARCH_SEPARATED_FOURIER_PROFILES.md](RESEARCH_SEPARATED_FOURIER_PROFILES.md): An interval Fourier stability result for separated profiles: common fourth-energy bound, conditional stability at the existing scalar threshold, and the order of limits along convergent spatial subsequences. No stronger universal density coefficient is claimed. Git blob `7745cd4460b860108c98921f5142b627356e7b89`; SHA256 `56b54d6e2cbaeeba96617ffe7cc0fbf1c1f4e4d33033a35fd7cfa88cb1ea5f76`.

## Verified finite six-tuple cover and the 245-declaration partial receipt

[Run 47439684362](https://github.com/tharunekam/math-work/actions/runs/47439684362) checked source `ec7ccec418b5b72d7e81fe5de107ecb025cc5739`. CoordinateIncidence (15), PackingDeficits (10) and SixFiberCover (4) added 29 accepted declarations relative to the previous 216. In particular, the exact finite covering bound E6(A,t) ≤ 36·|properBlocks(A,t)| + 72·|A|² now passes, as do the cleaned RepeatedExceptions proofs. All 35 passing compile logs are empty. SignedPairCounts, PackingVectors, GroupFourier and GroupSigned failed directly; eight dependent modules were unavailable. The final packing gap, odd-group noncoverage chain and root asymptotic are outside this partial receipt. The pinned definition-only prerequisite exited zero in 113.341 seconds. The [original receipt](checks/run-47439684362/artifact/development-receipt.json), [all 255 original artifact files](checks/run-47439684362/artifact/), and [artifact provenance](checks/run-47439684362/provenance.json) preserve the results exactly. The latest completely passing request is still the clean 114-declaration receipt. The 245 declarations here passed within an overall failed request; the root remains IN_PROGRESS with one excluded placeholder, no official check and no PR.

Two independently reviewed written results are recorded outside this Lean receipt:

- [RESEARCH_LONG_FORM_LOCAL_LIMITS.md](RESEARCH_LONG_FORM_LOCAL_LIMITS.md): Written gcd-one local-limit theorem for at least seven variables under scale-sensitive Fourier uniformity, with its common-divisor factor, arbitrary integer targets and negligible repeats. It yields disjoint solutions at positive-density targets, not a universal B3 density improvement. Git blob `e7d5f642189ad5cd6fa1bdcf5c02fcd7b6cb8f3d`; SHA256 `775c3b6cd66b1199a7a46c75f0115659bf0e0502fac6df64ebbe884268c88aae`.
- [RESEARCH_CORE_HOLE_SLACK.md](RESEARCH_CORE_HOLE_SLACK.md): Written weak-limit and variational calculation gives B ≤ (3λ/2)√(2ε), hence ε ≥ 2B²/(9λ²) for λ≥2. It does not give a positive lower bound for B or a universally improved coefficient. Git blob `0195fde275b16dee46d17c6f65d39523a822373c`; SHA256 `d1645a4bb299d9c95b2d0432637467247818eba05a38c4ee3e500f32af5915dd`.

The [bounded upstream resync](audits/upstream-resync-20261204T224719Z.json) records canonical main `7fb542724604139307b4f3306ddd2ad5cde9de5c`, fork main `da76c3544c958715e5a5f508905b940277d833c6`, and the unchanged pinned FormalConjectures commit. The exact root submission path was absent at that canonical commit. The four open canonical PR search hits contained descendants or reductions rather than the exact root path; the corresponding fork search returned no hits. This point-in-time observation does not change the problem's formal status.

## Corrected 346-declaration development request

After preserving the original 245-declaration partial receipt, four source modules were repaired without changing any audited theorem target: the two tag-filter membership equivalences, the packing-vector cardinality normalization, the two Fourier sum transpositions, and the group signed-fiber/multiset arguments. Their compiler and axiom audits will run against the same pinned environment. The exact new manifest contains 47 modules and 346 declarations (SHA256 `cd6872fb0825654d994ce9f473addf6516f53fdec8dc36993a901000f4907dbe`). Its results are pending. The latest partial and completely green receipts retain their distinct scopes, and the root remains IN_PROGRESS, with one excluded placeholder, no official check, and no upstream submission.

## Checked finite Fourier identities and the 290-declaration partial receipt

[Run 47442226356](https://github.com/tharunekam/math-work/actions/runs/47442226356) checked source `2ae47c3633221534afdfa9ea2171c2bf1198f4a5`. The exact receipt accepted 39 modules and 290 declarations using only the standard axiom allowlist. 38 of the passing compile logs are empty; the others contain 1 style warnings. The pinned upstream definition prerequisite exited zero in 169.316 seconds. The [original receipt](checks/run-47442226356/artifact/development-receipt.json), [all 267 original artifact files](checks/run-47442226356/artifact/), and [provenance](checks/run-47442226356/provenance.json) preserve all outputs and source bytes. PackingVectors (15), GroupFourier (8), GroupSigned (17) and CyclotomicModes (5) added 45 audited declarations relative to the preceding 245. GroupSigned's unused DecidableEq warning was the only output from a passing compile. SignedPairCounts failed at two decision-instance mismatches in reverse filter membership; SignedTransform failed at finite-sum permutations. Six subsequent imports were unavailable. The full packing gap and odd-group noncoverage chain remain unverified on this receipt.

The two directly failing modules and the one passing-module style warning have source repairs. Four new candidates add 18 declarations: RegionalMass (4) formulates regional signed-fiber identities, SignedCorrelation (6) encodes the six-tuple energy as a signed-fiber correlation, SupportOverlap (6) bounds translated overlap, and SupportExpansion (2) assembles the proposed shift expansion using the pending EnergyGap module. The [signed-correlation finite replay](validation/signed-correlation.js) and its [original runtime receipt](validation/signed-correlation.receipt.json) record 129,024 independently enumerated cases on 2,048 subsets, including 177 B3 sets, with zero reported correlation or overlap failures. This finite replay is not a Lean certificate or an asymptotic proof. The resulting 51-module / 364-declaration request remains unverified until its exact hosted run reports. The latest completely successful request is still the clean 114-declaration result; the latest partial receipt accepted 290. The original root theorem remains IN_PROGRESS with one excluded placeholder, no official check, no PR, and no upstream merge.

The following independently reviewed written results are outside the Lean checker scope:

- [RESEARCH_STATIONARY_CORE_PROJECTION.md](RESEARCH_STATIONARY_CORE_PROJECTION.md): Under o(N) missing core values, a stationary cubic-projection process has the stated second/fourth moments and spectral gap. This is a necessary limiting condition; it does not prove that such a process is impossible. Git blob `bf81b94a335d01318ab2efe42a38265e62420bd2`; SHA256 `b7d15e32bd09dd37f5ec85c0a70e5f4976feda862cb02bef4b608489e78855ce`.
- [RESEARCH_CORE_SIDEBANDS_AND_DEPENDENCE.md](RESEARCH_CORE_SIDEBANDS_AND_DEPENDENCE.md): Sideband conjugacy and sixth-order dependence under the projected equation. The conditional random-block extension explicitly requires a bounded conditional cubic operator on the completed tensor space; no density improvement is established. Git blob `999f671b639c3b72ebc76c28baec181f8c2c3341`; SHA256 `af338f7e1adb7eebb015a30da79eab653495c61efd298ccc2deda74a2e4352ee`.
- [RESEARCH_CYCLIC_SIDON_ZEROS.md](RESEARCH_CYCLIC_SIDON_ZEROS.md): A trace bound for Sidon Fourier zeros gives liminf h/m ≥ 1/2 for B3 sets in every sequence of cyclic groups, without parity or zero-free assumptions. The general finite abelian extension assumes z log m → 0 on subsequences where h = O(m). This controls a subleading hole term, not the leading interval density. Git blob `0a680d225e4122f49a1623548b9d0c692550c147`; SHA256 `f8096ea0857bc19b6674c1d3a6e379024d920441a7628395147ad93278745002`.

## Verified finite noncoverage in odd groups and localized six-sum candidates

[Run 47444063524](https://github.com/tharunekam/math-work/actions/runs/47444063524) checked source `52bf4a98b221be2191e636883c72e11f9c774f48`. The exact receipt accepted 47 modules and 341 declarations using only the standard axiom allowlist. 45 of the passing compile logs are empty; the others contain 2 style warnings. The pinned upstream definition prerequisite exited zero in 115.454 seconds. The [original receipt](checks/run-47444063524/artifact/development-receipt.json), [all 303 original artifact files](checks/run-47444063524/artifact/), and [provenance](checks/run-47444063524/provenance.json) preserve all outputs and source bytes. SignedPairCounts (15), SignedPairCapacity (4), ConcretePruning (6), SignedTransform (7), OddGroupGap (3), RegionalMass (4), SignedCorrelation (6), and SupportOverlap (6) passed for the first time, adding 51 declarations. In particular the finite noncoverage result is now verified: for an odd finite additive abelian group G and a B3 set A with |A| ≥ 2, there is an element outside A+A−A. This is an existence theorem; it does not formally prove the written asymptotic hole counts. One direct PairDeficits proof failed to use the inequality j ≠ i. The downstream PackingGap, EnergyGap and SupportExpansion modules therefore could not be imported.

The follow-up repairs the single direct proof error and the two passing-module warnings. Four candidates add sixteen declarations: TwoTorsion (4) applies finite Parseval to doubled labels; ResidualInterval (3) gives a weighted interval-kernel reduction; DenseEnergy (3) applies it to shifted sixth energy; and FourTwoInterval (6) formulates the four-positive/two-negative count with its finite exceptional correction. Two finite evidence packets accompany the written notes: the actual [Python mask probe](validation/probe_mask_gcd.py) and [its original SHA/version/stdout/exit-0 record](validation/MASK_GCD_PROBE_RECEIPT.txt); and the [four-two pair-capacity replay](validation/four-two-pair-capacity.js) with [its original runtime receipt](validation/four-two-pair-capacity.receipt.json), which records 327 sets, 44,465 shifts and 380,393 pair checks with zero recorded failures. Neither replay was substituted for a Lean proof. The resulting 55-module / 380-declaration request remains unverified until its exact hosted run reports. The latest completely successful request is still the clean 114-declaration result; the latest partial receipt accepted 341. The original root theorem remains IN_PROGRESS with one excluded placeholder, no official check, no PR, and no upstream merge.

The following independently reviewed written results are outside the Lean checker scope:

- [RESEARCH_RECIPROCAL_MASK_ROOTS.md](RESEARCH_RECIPROCAL_MASK_ROOTS.md): Analytic bounds on reciprocal versus non-reciprocal roots of actual integer B3 mask polynomials. An exact gcd estimate does not control near-reflected microscopic roots or exclude the limiting process. Git blob `4c6d54f91d2ce8e1af3b4bb02f101157a1756f2a`; SHA256 `fe8a36602355b1acacf1fc84fd8235180482f77b1272849f692021e621a36dfd`.
- [RESEARCH_PROJECTIVE_SIXTH_ESCAPE.md](RESEARCH_PROJECTIVE_SIXTH_ESCAPE.md): At the scalar threshold, the conditional stationary process obeys a phase-alignment identity for escaping sixth moments and a constraint on its pure cubic spectrum. This is a necessary limiting identity, not a strict density improvement. Git blob `06a1ea1f30134403c17bb213a715016d3aba8eaa`; SHA256 `6e6b8d275ee94aa550734bfe0a6f339f2c9bf2f1fd7eddbf40cde4d51f8d40d0`.
- [RESEARCH_DENSE_SIX_SUM_BOUNDS.md](RESEARCH_DENSE_SIX_SUM_BOUNDS.md): Finite pair identities and interval-kernel bounds for ordered four-positive/two-negative and related dense six-sums. The note establishes a written inequality; the new Lean module targets bounded finite pieces and does not prove the root asymptotic. Git blob `a92050e4db9299d1c62ac2281359e6f951d15cd2`; SHA256 `ac248e30e99a1f07193d974539f65ea5d6fd5ea4b58bcdfe24fc2a3557170fd9`.

## Clean 380-declaration receipt and four separate written results

The complete 55-module request passed with no compiler or linter output in any compile log. All 380 declarations were audited on the same source commit. The exact finite theorems and original receipt are summarized above. The following independently reviewed written results remain outside that Lean receipt:

- [RESEARCH_PRINCIPAL_SIXTH_EXHAUSTION.md](RESEARCH_PRINCIPAL_SIXTH_EXHAUSTION.md): Under the o(N) signed-core-hole hypothesis, the written proof gives a conditional sixth-moment exhaustion statement for the limiting process. It does not establish that hypothesis for all integer B3 sets. Git blob `7470b2a8d3f4e1823b1c0a76d95e25684de2d9a7`; SHA256 `b5648b961afef3c775e53be5bff7b1c8ade625a75f5dd63e2f2f2f32d8bb405e`.
- [RESEARCH_CORE_HOLE_CONVERSE.md](RESEARCH_CORE_HOLE_CONVERSE.md): A lower bound on the core hole fraction β quantifies loss from scalar saturation, including a stronger exponent from interval mass of the scalar minimizer. No universally positive β is asserted. Git blob `05b4f2f91ce988f23f558ef76201eb798f1eba73`; SHA256 `34d3eeac95bfdb7f2ae97794afb0e56baea89fa69189ee94f8d5dbd1f5918d55`.
- [RESEARCH_PAIR_COMPLEMENT_BALANCED_GAP.md](RESEARCH_PAIR_COMPLEMENT_BALANCED_GAP.md): A separate written pair-complement argument gives the density-free balanced ordered-six leading coefficient (6/7)(√53−5)<1.955. It is stronger than, and not part of, the Lean bound with coefficient 2−1/5000. Git blob `0e003a77a6d277d6eafae14c5b32c7beed0d89ac`; SHA256 `bdb864b307dfa18d92f456ed55907b6a821e6d8001c4226a3f613b46f233e1f0`.
- [RESEARCH_UNCONDITIONAL_FOUR_TWO_GAP.md](RESEARCH_UNCONDITIONAL_FOUR_TWO_GAP.md): The written unconditional four-positive/two-negative estimate has leading coefficient 72/37 with an O(m²) correction. The Lean receipt verifies the separate finite interval-kernel inequality, not this leading-coefficient result. Git blob `b6b0f987bdd521c7d6b49cead8e1e64e81127652`; SHA256 `3c4a74ac35f7a0c4e773b6a3bd29a23827ff61adb1bf713d8181875cecc359b6`.

## Corrected 411-declaration development request

The preceding exact request is completely green: 55 modules, 380 standard-axiom declarations, all 55 compile logs empty. Six additional candidates now start the finite pair-complement formalization: W34DensestSubset (3), W34FourTwoFamily (6), W34ProperOrderings (5), W34AbsPair (4), W34FourTwoMatch (10), and W34ProperResidual (3). The final candidate seeks the proper-block interval bound with no 18m² error. These additions do not change any of the already checked 380 source files. The exact new manifest contains 61 modules and 411 declarations (SHA256 `a17275ead43fb0491355dababb28c5dd7df84610264fe26f321dd28e870e288a`). Its results are pending. The latest partial and completely green receipts retain their distinct scopes, and the root remains IN_PROGRESS, with one excluded placeholder, no official check, and no upstream submission.

## Finite counting proofs and checker receipt, 2026-12-04T23:54:17Z

Run [47447666744](https://github.com/tharunekam/math-work/actions/runs/47447666744) compiled 59 of 61 modules with empty compiler logs and audited 398 of 411 declarations. The new passing modules prove the densest-subset reduction, the basic four-positive/two-negative block count, exact proper-block ordering counts and four real absolute-value inequalities. The remaining two modules failed in simplification of a Boolean branch and qualification of the residual function. The original 369 artifact files and checksum manifest are preserved in `checks/run-47447666744`. The complete 380-declaration result remains available at its original source commit.

The next request qualifies the residual function, simplifies both Boolean branches, adds an off-diagonal absolute-value inequality and includes ten additional modules for the balanced and four-positive/two-negative finite bounds. Its 71 modules and 454 declarations await compilation. Two written proofs are included alongside the Lean sources, `RESEARCH_SIGNED_CORE_FREE_EXTENSIONS.md` and `RESEARCH_MODULAR_TRIPLE_EQUIDISTRIBUTION.md`. The latter derives modular equidistribution and excludes secondary Fourier peaks under the full-core hypothesis. The upstream asymptotic theorem remains open.

## Development checker results at 2026-12-05T00:06:27Z

[Run 47450444110](https://github.com/tharunekam/math-work/actions/runs/47450444110) accepted 426 of 454 declarations in 64 of 71 modules. Direct compiler errors occurred in W34FourTwoComplement, W34PairAverages. All passing compiler logs are empty. The original 414 files, receipt and provenance are archived in `checks/run-47450444110`. The new request contains 488 declarations in 78 modules. Its candidate modules and repairs are recorded in the manifest. Written analysis and replay files added in this checkpoint are `RESEARCH_MODULAR_CUBE_RATE.md`, `RESEARCH_FOUR_POINT_SIGNED_MARKS.md`, `audits/upstream-resync-20261204T234158Z.json`, `RESEARCH_MODULAR_MARKED_RECTANGLES.md`. The root asymptotic theorem remains in progress with one explicit placeholder in the excluded skeleton.

The checker accepted the exact proper-residual interval bound, both endpoint selection modules, five absolute-value pair estimates and all four representative ordered-exception bounds. The current request repairs the two direct failures and includes the full ordered four-positive/two-negative count, its permutation and counting lemmas, and finite-group smoothing estimates. The stronger finite counting conclusions await the new check.

## Signed holes and five-label transport, 2026-12-05T00:17:21Z

`RESEARCH_ORDER_FOUR_SIGNED_HOLES.md` gives the written proof that odd-cardinality sets have a signed hole under its stated finite-group hypotheses. The original six-label enumeration and its receipt cover the seven abelian groups of order 96. The five-label transport replay checks 202,202 shifts across 6,414 finite B3 sets. These files record written mathematics and finite computations. The Lean development run for source `f1e9cbd535e247c7c5407dab98f4384fddbd0dc6` is tracked separately.

## Development checker results at 2026-12-05T00:18:53Z

[Run 47451933150](https://github.com/tharunekam/math-work/actions/runs/47451933150) accepted 445 of 488 declarations in 68 of 78 modules. Direct compiler errors occurred in W34FourTwoCount, W34FourTwoDegree, W34BalancedDebit, W34ModularCubeRate, W34FourTwoPerm. The compiler reported style warnings in W34PairAverages. The original 447 files, receipt and provenance are archived in `checks/run-47451933150`. Written analysis and replay files added in this checkpoint are `RESEARCH_PERFECT_B3_CLASSIFICATION.md`. The root asymptotic theorem remains in progress with one explicit placeholder in the excluded skeleton.

`RESEARCH_PERFECT_B3_CLASSIFICATION.md` gives a written proof that every finite B3 set of at least four labels in a finite abelian group leaves a point outside its signed sumset. The Lean archive here verifies the declarations itemized in its receipt. The general classification and the interval asymptotic have distinct statements.

## Finite transport and order-four character proofs, 2026-12-05T00:19:27Z

The new request checks 528 declarations across 85 modules. It repairs the five direct compiler failures from the previous run and removes the two linter warnings in `W34PairAverages`. The seven new modules derive the finite five-label transport inequalities through their specialization to natural labels and the order-four character obstruction. `RESEARCH_SPARSE_STEP_SIGNED_MARKS.md` records the related written result. The original run and its 445 audited declarations remain identified by their archived source and receipt.

## Finite-group proof sources, 2026-12-05T00:34:55Z

This checkpoint adds 20 research source modules containing 87 candidate declarations for the finite-group classification. They cover prime-power reduction, Fourier vanishing, exact projection fiber sizes, transport to a graph, graph moment identities, odd cardinality, and two labels per source fiber. Their source digests have been checked. The formal request still points to the preceding 85-module source commit `dc512c5ef0d172271af89f13f586db1df91ceab9`, whose checker is running. `RESEARCH_POLYNOMIAL_PHASE_MARKS.md` records a written interval result for quadratic and cubic phases under positive cubic density.

## Development checker results at 2026-12-05T00:36:57Z

[Run 47453529508](https://github.com/tharunekam/math-work/actions/runs/47453529508) accepted 473 of 528 declarations in 75 of 85 modules. Direct compiler errors occurred in W34BalancedDebit, W34FourTwoGap, W34FourTwoOrdered, W34SmoothedEnergy, W34FiveTransportAlgebra. All passing compiler logs are empty. The original 489 files, receipt and provenance are archived in `checks/run-47453529508`. The new request contains 635 declarations in 110 modules. Its candidate modules and repairs are recorded in the manifest. Written analysis and replay files added in this checkpoint are `RESEARCH_POLYNOMIAL_PHASE_MARKS.md`. The root asymptotic theorem remains in progress with one explicit placeholder in the excluded skeleton.

The preceding checker accepted all three order-four modules with empty compiler logs, including the finite signed-hole theorem under an order-four character. Its source and transitive axiom report are in the original receipt. The current manifest adds the odd-cardinality classification candidates, the branch for cardinality divisible by four, Hall fiber and graph reductions, and the two-label moment argument. Their Lean verdict is pending.

## Hole counts for order-four characters and the two-label Parseval calculation, 2026-12-05T00:43:26Z

`RESEARCH_TWO_PRIMARY_HOLE_EQUIDISTRIBUTION.md` records the written bounds and exact character identities for the hole set. Its original Python replay and receipt check 2,007 character identities across 632 B3 sets. `RESEARCH_TWO_LABEL_PARSEVAL.md` gives the integer Parseval congruence used to analyze opposite labels in the two-label fibers. The 110-module Lean run remains tied to the preceding source commit.

## Development checker results at 2026-12-05T00:53:11Z

[Run 47455673576](https://github.com/tharunekam/math-work/actions/runs/47455673576) accepted 499 of 635 declarations in 82 of 110 modules. Direct compiler errors occurred in W34BalancedGap, W34FiveTransportAlgebra, W34GroupTest, W34HallCharacters. The compiler reported style warnings in W34HallReduction. The original 585 files, receipt and provenance are archived in `checks/run-47455673576`. Written analysis and replay files added in this checkpoint are `RESEARCH_MODULAR_SPATIAL_MOMENTS.md`. The root asymptotic theorem remains in progress with one explicit placeholder in the excluded skeleton.

`W34FourTwoOrderedGap.fourTwo_unconditional_bound` now proves that the ordered four-positive/two-negative representation count at every integer shift is at most `(72/37) m³ + 78 m²`, where `m` is the cardinality of the B3 set. `W34SmoothedEnergy.smoothed_energy_bound` also passed for every nonnegative smoothing function on a finite abelian group and every nonempty B3 set. The reviewed `RESEARCH_MODULAR_SPATIAL_MOMENTS.md` gives explicit finite penalties for the additional spatial moment restrictions. It remains a written derivation.

## Finite classification and interval estimates, 2026-12-05T00:54:33Z

The new request checks 709 declarations in 127 modules, including the complete candidate theorem that every finite abelian B3 signed sumset with at least four labels has a hole, explicit small examples and further finite interval algebra. It repairs four direct errors from the 110-module run and cleans the HallReduction warnings. A worker-only driver now overlaps the preceding module’s axiom audit with the next sequential compile. Its synthetic scheduling test and exact reproduction command are archived under `checker/tests`. The original development result covers 499 declarations. The current new candidates and driver await hosted Lean execution.

## Interval counts and transport estimates, 2026-12-05T00:58:24Z

The reviewed manuscripts `RESEARCH_SPATIAL_TRANSPORT_STABILITY.md`, `RESEARCH_GROWING_MODULUS_CONDITIONAL_TRANSPORT.md` and `RESEARCH_INTERVAL_COUNT_STABILITY.md` give quantitative bounds for the limiting spatial law, mass-weighted conditional transport across growing moduli, and the unweighted count of labels on an arbitrary integer subinterval. The variational minimizer satisfies `γ(J)^3 ≤ |J|`, sharpened to `γ(J)^3 ≤ |J|/3` for intervals on one side of the midpoint. The attached upstream audit checked the exact proof path and the changed files in all eleven open textual matches. The canonical root file still returned 404. These records accompany the existing 127-module request.

## Development checker results at 2026-12-05T01:05:56Z

[Run 47457755346](https://github.com/tharunekam/math-work/actions/runs/47457755346) accepted 573 of 709 declarations in 93 of 127 modules. Direct compiler errors occurred in W34FiveTransportNat, W34HallCharacters, W34OddGraphArithmetic, W34TwoLabelQuotient, W34PrimeQuotient, W34QuotientCentroid, W34TwoSignLedger, W34SignParseval, W34SpatialStability. The compiler reported style warnings in W34GraphExponent, W34TwoLabelConstraint, W34SmallPerfect. The original 669 files, receipt and provenance are archived in `checks/run-47457755346`. Written analysis and replay files added in this checkpoint are `RESEARCH_IRREDUCIBLE_MASK_FACTOR.md`, `RESEARCH_TWO_PRIMARY_HOLE_EQUIDISTRIBUTION.md`, `experiments/order_four_hole_replay.py`, `experiments/order_four_hole_replay_receipt.json`. The root asymptotic theorem remains in progress with one explicit placeholder in the excluded skeleton.

The receipt now includes `W34BalancedGap.ordered_balanced_gap`, the bound `(6/7)(√53−5)m³ + 72m²` on the ordered balanced six-term count for a nonzero shift. It also includes three explicit small perfect signed sumsets and the finite-group five-label transport theorem. The scheduler comparison found exact agreement on 81 stable passing modules and at least 237.551 seconds of overlapping recorded commands during the 481-second checker step. The order-four hole manuscript and matching replay now use the stronger parity thresholds and give a leading lower bound of one for the corresponding `liminf h/√m`.

## Integer interval reduction and canonical lower proof, 2026-12-05T01:07:24Z

The 723-declaration request adds `W34IntervalRoot`, `W34DensityLimit` and `W34VerifiedLowerBridge` and repairs all nine direct diagnostics from the 127-module run. The last bridge is the sole trigger for the pinned lower-proof prerequisite. Its 152,967 unmodified bytes are addressed by canonical commit `376d9f4680c31697433c5452c268a9c3feadc85c` and Git blob `38dbff67cd4b942e4701b62ae5c4d418c9a4eeed`. The worker must compile that source and verify the transitive axioms of its exported `OMA.solution` before the bridge can compile. Independent modules continue if this special prerequisite fails. The root-equivalence candidates and the absolute coefficient-one upper bound remain distinct. The preceding receipt covers 573 development declarations.

## Six-term counts, signed spacing and mask factors, 2026-12-05T01:15:45Z

The new written interval estimates bound both six-term counts by a coefficient controlled by the Wasserstein distance of the label distribution from the uniform law. The corresponding limiting coefficient for global extremal arrays is at most 28/15. The signed-spacing manuscript obtains an explicit improvement over the leading `m³/9` lower bound for mean ordered pairwise distance, with its stated finite error. The mask-factor result applies to all distinct subsets. A separate Walsh inverse estimate includes its original exact replay and receipt. These are written research results. The developing Lean proof request still identifies its original 130-module source.

## Development checker results at 2026-12-05T01:22:29Z

[Run 47459244996](https://github.com/tharunekam/math-work/actions/runs/47459244996) accepted 640 of 723 declarations in 108 of 130 modules. Direct compiler errors occurred in W34OddGraphGap, W34TwoHistogram, W34OddTargetGap, W34PrimeQuotient, W34TwoSignLedger, W34HallPairGraph, W34ParitySection, W34SignRank and W34DensityLimit. The lower-source download prevented W34VerifiedLowerBridge from starting. The compiler reported style warnings in W34HallInduction, W34HallGraph, W34HallProduct, W34GraphCosets, W34TwoLabelConstraint, W34SidonDerivative, W34SpatialStability. The original 722 files, receipt and provenance are archived in `checks/run-47459244996`. Written analysis and replay files added in this checkpoint are `RESEARCH_EXTREMAL_PROFILE_SIX_TERM_COUNTS.md`, `RESEARCH_GINI_SIGNED_SPACING.md`. The root asymptotic theorem remains in progress with one explicit placeholder in the excluded skeleton.

The six `W34IntervalRoot` declarations compiled and passed their axiom audits using an explicit lower-bound hypothesis. The request for `W34VerifiedLowerBridge` stopped before compilation when the pinned lower-source URL returned HTTP 429. A local byte-identical mirror will remove that download from the next development run. The two revised manuscripts in this checkpoint are written results.

## Development request at 2026-12-05T01:25:26Z

The request contains 744 declarations in 133 modules. It includes the three new interval modules `W34TrimmedMarginal`, `W34GiniSpacing`, and `W34ExtremalRestriction`, plus the listed source repairs. The checker reads one byte-identical copy of the canonical lower-bound proof from the worker checkout and audits `OMA.solution` before the dependent bridge. The coefficient-one upper bound remains open and no official submission was made.

## Fourier peak and phase concentration at 2026-12-05T01:31:14Z

`RESEARCH_FOURIER_PEAK_INVERSE.md` proves that, at positive cubic density, a near-unit Fourier amplitude forces the frequency close to a bounded-denominator rational and most labels into one residue class. `RESEARCH_OCCUPIED_PHASE_ARC.md` derives the corresponding rational approximation when a fixed positive fraction of labels lies in a shrinking phase arc. These are written proofs. The active Lean request is [run 47461264889](https://github.com/tharunekam/math-work/actions/runs/47461264889) on source `ba145ad957e2d291b7799ceb001ac2d2f8fd7e59`. The coefficient-one upper bound remains open.

## Development checker results at 2026-12-05T01:37:54Z

[Run 47461264889](https://github.com/tharunekam/math-work/actions/runs/47461264889) accepted 689 of 744 declarations in 118 of 133 modules. Direct compiler errors occurred in W34OddGraphGap, W34TwoPrimary, W34PrimeQuotient, W34SignCongruence, W34TrimmedMarginal, W34GiniSpacing. A failed prerequisite prevented compilation of W34VerifiedLowerBridge. The compiler reported style warnings in W34SidonDerivative, W34HallPairGraph, W34ParitySlice. The original 766 files, receipt and provenance are archived in `checks/run-47461264889`. Written analysis and replay files added in this checkpoint are `RESEARCH_ALL_GROUP_HOLE_GROWTH.md`, `experiments/all_group_hole_growth.py`, `experiments/all_group_hole_growth_receipt.json`, `RESEARCH_OCCUPIED_PHASE_ARC.md`. The root asymptotic theorem remains in progress with one explicit placeholder in the excluded skeleton.

The upstream lower construction compiled in 19.046 seconds. Lean independently printed `propext`, `Classical.choice` and `Quot.sound` for `OMA.solution` and exited zero. The generated axiom-audit file also emitted a missing module-docstring warning, causing the strict parser to reject the prerequisite. `W34VerifiedLowerBridge` therefore had no compilation attempt. Both `W34DensityLimit` and `W34ExtremalRestriction` compiled and passed their axiom audits. The all-group hole-growth manuscript and its replay concern finite abelian groups. The revised occupied-phase-arc manuscript gives the sharper lattice-area argument. The interval root upper bound remains open.

## Interval phase and cyclic relabeling request at 2026-12-05T01:40:08Z

The request contains 756 declarations in 135 modules. It adds `W34OccupiedArc`, `W34CyclicRelabel`, and the vector-space quotient helper; it also repairs the six direct compiler errors from run 47461264889. The canonical prerequisite audit now has a module docstring. The worker regression fixture reproduces the previous failure and passes after this change with the same strict parser. `RESEARCH_MINOR_ARC_CYCLIC_TRANSFER.md` and `RESEARCH_THRESHOLD_HOLE_COSET_RIGIDITY.md` record written results. The root remains open.

## Development checker results at 2026-12-05T01:52:51Z

[Run 47462831618](https://github.com/tharunekam/math-work/actions/runs/47462831618) accepted 746 of 756 declarations in 131 of 135 modules. Direct compiler errors occurred in W34OddPerfectGap, W34FourHallGraph. The compiler reported style warnings in W34HallMixed, W34PairQuotientOrder, W34TwoSignSector, W34PairPerfectGap, W34CyclicRelabel. The original 813 files, receipt and provenance are archived in `checks/run-47462831618`. Written analysis and replay files added in this checkpoint are `RESEARCH_INTERVAL_RESIDUE_UNION_CODES.md`, `experiments/interval_residue_union_codes.py`, `experiments/interval_residue_union_codes_receipt.json`, `UPSTREAM_RESYNC_20261205T014336Z.json`, `RESEARCH_PERFECT_B3_CLASSIFICATION.md`, `RESEARCH_MINOR_ARC_SIGNED_WINDOWS.md`. The root asymptotic theorem remains in progress with one explicit placeholder in the excluded skeleton.

The pinned canonical lower-bound proof compiled in 17.014 seconds and its strict `OMA.solution` axiom audit passed in 2.720 seconds. `W34VerifiedLowerBridge.root_iff_cubic_upper` and `.root_iff_density_limits` compiled and passed their audits. Both equivalences derive the exact upstream statement from the remaining coefficient-one upper bound, with the lower bound supplied by the canonical proof. The lower proof and both equivalences used only `Classical.choice`, `Quot.sound` and `propext`. No proof of the upper bound has been obtained. `W34PairPerfectGap.signedSupport_ne_univ` is also kernel-checked for the two-label product case. The general finite classification is still awaiting two direct repairs and their dependent modules. The written classification manuscript now attributes its known small-size cases to Schubr, Theorem 8.1. The independent residue-code replay and upstream resync are included in this checkpoint.

## Precise remaining upper bound at 2026-12-05T01:53:33Z

The excluded `ProofSkeleton.lean` now derives the exact upstream `type_of% @Erdos241.erdos_241` from the verified `root_iff_density_limits` equivalence. Its sole explicit `sorry` occurs in `W34RootResearch.cubic_density_limit_le_one`, asserting `W34DensityLimit.LimitsAtMostOne` for arbitrary convergent cubic densities of integer B3 sets on expanding intervals. This file is outside the verified manifest. Erdos241.erdos_241 remains IN_PROGRESS.

## Interval geometry, residue codes and finite classification at 2026-12-05T01:54:28Z

The request covers 789 declarations in 142 modules. It includes the interval arc and cyclic code results, the proposed equivalence with the limsup of the true upstream maximum, and repairs to the last two direct errors in the finite-group classification chain. `RESEARCH_GALOIS_HOLE_SPECTRUM.md` is a written finite-group result. The excluded proof skeleton retains its one open density-limit assertion.

## Finite-group signed-hole estimates at 2026-12-05T01:55:17Z

`RESEARCH_GALOIS_WEIGHTED_HOLES.md` and `RESEARCH_ROTATED_GALOIS_GAP.md` give independently reviewed written proofs of a square-root-order lower bound for the number of missing signed triples in finite abelian groups. Their structural companion `RESEARCH_GALOIS_HOLE_SPECTRUM.md` and the separate integer-interval study `RESEARCH_MINOR_ARC_SIGNED_WINDOWS.md` are already in this packet. These manuscripts extend the finite-group and interval research while the coefficient-one bound remains open.

## New interval candidates at 2026-12-05T02:09:52Z

The worker branch now contains 6 additional candidate source modules (`W34DigitBoxes`, `W34FourierPeak`, `W34FourierPeakInverse`, `W34ResidueCompression`, `W34SpreadReduction`, `W34SpreadPeak`). They cover digit boxes, Fourier peaks, residue-class compression and the proposed sharp reduction for spread sets. Their contents are outside the active 789-declaration request, which remains tied to `37f8f3c960fcef11912f393e52668925695cafce`. The digit-box note, exact finite replay and conditional common-zero manuscript are preserved alongside them. The upper bound in the excluded skeleton remains unproved.

## Extremal Gini gap and finite records at 2026-12-05T02:15:16Z

`RESEARCH_EXTREMAL_GINI_GAP.md` gives a written quantitative lower bound for the limiting Gini mean difference along globally extremal interval sequences and derives the shifted correlation estimates using the earlier trimmed-marginal argument. `RESEARCH_MODULAR_CUBE_RATE.md` now identifies Yu’s primary-source theorem for the leading coefficient. `W34FiniteRecords` is a new candidate formal reduction to record lengths. It is outside the active 789-declaration request. The coefficient-one interval upper bound remains open.

## Focused finite classification and interval verification at 2026-12-05T02:21:55Z

The compile step of [run 47464307530](https://github.com/tharunekam/math-work/actions/runs/47464307530) failed. GitHub marked the always-run artifact upload skipped and exposed no individual declaration receipt at this observation. The preceding 746-declaration receipt remains the verified baseline. The new request contains the complete imports of six current targets and audits all 335 named declarations in its 70 modules. All 151 candidate sources and 830 named checks are retained in `checker/development-catalog.json`. The worker driver, Lean version and accepted axiom set are unchanged. The new run excludes the unrelated address-code enumeration. Root status remains IN_PROGRESS.

## Secondary Fourier gaps and interval density studies at 2026-12-05T02:29:25Z

The updated written studies cover a uniform secondary Fourier gap, the shifted-correlation variance bound, digit large deviations, weighted core rigidity and reflected root tests. The digit large-deviation replay and its original receipt accompany the manuscript. `W34KernelVariance` adds eight candidate audit targets for the variance argument. The cumulative catalog now contains 152 modules and 838 named checks. The 70-module focused request and its source hashes remain unchanged; the exact interval upper bound remains open.

## Independent White upper-bound check at 2026-12-05T02:42:39Z

The worker requests a separate check of the unrounded transfer from the canonical White certificate. Its original 349,671 bytes match both the Git blob and SHA256 in `pinned-sources/W34CanonicalWhite.source.json`. The target imports the White construction and its own five-declaration bridge. Six small support modules trigger and verify the pinned upstream definition build. This request has its own workflow group, and the pending finite-classification and interval request remains intact. The unrounded numerical estimate is awaiting a kernel receipt.

## Preserving the core request during GitHub queue recovery at 2026-12-05T02:47:28Z

GitHub still reported zero jobs in the pending 70-module core request. The failed full run had exceeded the configured job deadline without releasing its concurrency group. The generic family now requests three entirely separate Mathlib-only modules. The core request will be issued in its isolated group only after GitHub confirms that its original pending run was superseded without executing a job. The active White request is unaffected. Both new finite White source candidates are checkpointed for the later White family request.

## Core verification moved without duplicate computation at 2026-12-05T02:48:35Z

GitHub marked the original 70-module run 47467103376 cancelled, and its API reported exactly zero jobs. The disjoint algebra request is run 47469607162. The worker reissued the identical core manifest in the isolated core group after checking its SHA256, all 70 source Git blobs, the worker driver, and the pinned prerequisite objects against the original request. No mathematical results were claimed from the superseded run. The original failed full-run and White checks were left in place.

## 2026-12-05T02:55:58Z Independent algebra, interval research and final runner evidence

The three-module algebra run 47469607162 on ab05de4eeca8fd7f29b0de87212f2379034651df verified both W34WhiteFiniteAlgebra declarations with the standard axioms. Its compile log contains three style warnings. KernelVariance and QuantileCenters produced direct diagnostics. The exact 18 artifact members and independent command audit are under checks/run-47469607162. The next generic request checks corrected KernelVariance and QuantileCenters with the four-declaration sextuple sieve. The corrected White finite algebra is checkpointed for the separate White family.

The historical 142-module run 47464307530 finished cancelled, the upload step was skipped and GitHub returned no artifacts. The completed job log returned HTTP 404. Its final GitHub metadata is preserved under checks/run-47464307530/github. No declarations are credited to it. Core and White continue in separate jobs.

This checkpoint also stores the signed residue-window candidate, the bounded-read digit and spread local-limit manuscripts, the signed-cap witness and numerical profile probe, the Bose–Chowla sign quotient analysis and its replay, plus the latest upstream resync. Written analysis and numerical replays remain distinct from Lean evidence. The excluded root proof still has one open cubic-density bound; official_checked remains false.

## 2026-12-05T02:57:07Z core development result

Run 47469710883 on 75fb3bf97c2f93279ed9d850c7b129740a3b4e20 compiled and audited 57 of 70 modules (290 of 335 requested names). Accepted declarations use the standard allowed axioms. Arithmetic or analytic conclusions remain scoped to their accepted statements. The development job recorded 5 direct failures in W34FourPerfectGap, W34LatticeStrip, W34RootLimsup, W34FourierPeak, W34ResidueCompression. The other failed modules, if present, are identified individually in the original receipt. 0 accepted modules had nonempty compiler output. The unmodified artifact members, including actual compile and audit invocations, are under checks/run-47469710883/artifact, with provenance beside them. The complete original interval theorem remains IN_PROGRESS with one explicit cubic-density gap.

Accepted endpoints in this request include the canonical lower-bound bridge, the odd-cardinality and two-label perfect-support exclusions, the Hall graph for four-divisible cardinality and the equivalence using finite density records. The full perfect-support classification and the separated Fourier upper reduction await further compiler checks.

## 2026-12-05T02:58:49Z core verification request

The five directly failing sources from the archived focused run were corrected. All 70 modules retain their audited declaration lists. The request contains 70 modules and 335 named audits. SHA256 ad6c8b74c4a6df7a9ced73782e00abef5673b17c326e37262522ab1c03ced83a. The preceding run 47469710883 was already terminal before this request. The root remains IN_PROGRESS with its one open cubic-density inequality. The same checkpoint saves RESEARCH_BOSE_FOUR_LABEL_MIXING.md as research material.

## 2026-12-05T02:59:14Z algebra development result

Run 47470408016 on 550a807be98a6b79201737b8b009bb9fe15c52d1 compiled and audited 3 of 3 modules (18 of 18 requested names). Accepted declarations use the standard allowed axioms. Arithmetic or analytic conclusions remain scoped to their accepted statements. The development job recorded 0 direct failures. The other failed modules, if present, are identified individually in the original receipt. 1 accepted modules had nonempty compiler output. The unmodified artifact members, including actual compile and audit invocations, are under checks/run-47470408016/artifact, with provenance beside them. The complete original interval theorem remains IN_PROGRESS with one explicit cubic-density gap.

## 2026-12-05T03:02:03Z algebra verification request

The previous independent algebra run passed all 18 declarations. This request audits the four-label cubic-pencil identities and recompiles the cleaned quantile estimates. The request contains 2 modules and 14 named audits. SHA256 c02c612bd829375d2b51700e502c25b690f3ed64fd266927dce005ee824c2c50. The preceding run 47470408016 was already terminal before this request. The root remains IN_PROGRESS with its one open cubic-density inequality. The same checkpoint saves RESEARCH_LOCAL_SIGNED_MARK_AVERAGING.md, RESEARCH_INTEGER_MARK_TRANSPORT_MODEL.md as research material.

## 2026-12-05T03:03:26Z white development result

Run 47469154284 on f1882e24c317f12f0a9ebd9186a0b9fba614fdbc compiled and audited 6 of 8 modules (42 of 52 requested names). Accepted declarations use the standard allowed axioms. Arithmetic or analytic conclusions remain scoped to their accepted statements. The development job recorded 1 direct failures in W34CanonicalWhite. The other failed modules, if present, are identified individually in the original receipt. 0 accepted modules had nonempty compiler output. The unmodified artifact members, including actual compile and audit invocations, are under checks/run-47469154284/artifact, with provenance beside them. The complete original interval theorem remains IN_PROGRESS with one explicit cubic-density gap.

## 2026-12-05T03:03:43Z white verification request

The unchanged authenticated upstream White source hit its initial 900-second per-command limit without emitting a diagnostic. This request uses the worker driver’s supported 1800-second ceiling and includes the finite algebra and finite composition candidates. The request contains 10 modules and 57 named audits. SHA256 15750cca22871f47f43d63e6fcd5465825749d9f21bf768241738052384973bf. The preceding run 47469154284 was already terminal before this request. The root remains IN_PROGRESS with its one open cubic-density inequality. The same checkpoint saves RESEARCH_BOSE_CUBE_MIXED_CHARACTERS.md as research material.

## 2026-12-05T03:04:49Z algebra development result

Run 47470966670 on 244740687b86b1867516d658754b46fe6b282584 compiled and audited 2 of 2 modules (14 of 14 requested names). Accepted declarations use the standard allowed axioms. Arithmetic or analytic conclusions remain scoped to their accepted statements. The development job recorded 0 direct failures. The other failed modules, if present, are identified individually in the original receipt. 0 accepted modules had nonempty compiler output. The unmodified artifact members, including actual compile and audit invocations, are under checks/run-47470966670/artifact, with provenance beside them. The complete original interval theorem remains IN_PROGRESS with one explicit cubic-density gap.

## 2026-12-05T03:05:06Z algebra verification request

This distinct digit and residue request selects the complete transitive source closure of ResidueUnionCodes, ExplicitResidueCodes, DigitBoxes and SignedResidueWindow. The preceding floating-point/research material is outside the proof request. Its four finite interval endpoints had no receipt from the cancelled historical job. The request contains 12 modules and 91 named audits. SHA256 6a007f421b3a8a928339b2f17b1059a510585243c906370884a1d5860124a464. The preceding run 47470966670 was already terminal before this request. The root remains IN_PROGRESS with its one open cubic-density inequality. The same checkpoint saves experiments/factor_white_certificate.py as research material.

## 2026-12-05T03:11:23Z core development result

Run 47470641200 on 1d47a4876e723bb3b21192efedeafc9496dcc4b8 compiled and audited 65 of 70 modules (324 of 335 requested names). Accepted declarations use the standard allowed axioms. Arithmetic or analytic conclusions remain scoped to their accepted statements. The development job recorded 1 direct failures in W34ArcInverse. The other failed modules, if present, are identified individually in the original receipt. 3 accepted modules had nonempty compiler output. The unmodified artifact members, including actual compile and audit invocations, are under checks/run-47470641200/artifact, with provenance beside them. The complete original interval theorem remains IN_PROGRESS with one explicit cubic-density gap.

The complete finite abelian group signed-support classification is verified in this receipt. For every B3 subset A with at least four elements there exists a group element outside A+A−A. This finite result does not supply the coefficient-one upper bound in the original interval problem.

Additional accepted statements: W34VerifiedLowerBridge.root_iff_density_limits, W34RootLimsup.root_iff_upperLimit_one, W34SpreadReduction.root_iff_spreadUpper, W34FourierPeak.captured_arc, W34FiniteRecords.root_iff_recordUpper.

## 2026-12-05T03:13:10Z core verification request

This request recompiles the complete transitive source closures of the finite-group classification and separated Fourier reduction. It includes the ArcInverse cast repair and the three diagnosed style cleanups. The request contains 69 modules and 326 named audits. SHA256 0a17057a52ad661dded8194e7befbf42f9a90856857e8877eb95e79d651c0c93. The preceding run 47470641200 was already terminal before this request. The root remains IN_PROGRESS with its one open cubic-density inequality. The same checkpoint saves experiments/replay_bose_mixed_cube.py, experiments/bose_mixed_cube_receipt.json, experiments/factor_white_certificate.txt, RESEARCH_BOSE_LOCAL_CARRY_TRANSFER.md, RESEARCH_BOSE_CUBE_MIXED_CHARACTERS.md, RESEARCH_BOSE_ALL_FIXED_QUOTIENTS.md, RESEARCH_MODULAR_SQUARE_ROOT_LOG_RATE.md as research material.

## 2026-12-05T03:14:02Z Exact current-source coverage

At source 83aedd1d31a520c3e8be46090686e3c9f8ee27d7, 141 of 159 inventory modules and 795 of 872 named declarations have matching complete dependency closures in the listed archived receipts. The index under checks/coverage-current-sources-20261205T0313Z.json records each module, its direct imports, current hash and matching run. It preserves separate historical proof claims for sources replaced by later linter cleanups. The current core request contains 69 modules/326 named audits for PerfectClassification and SeparatedRoot. The digit/residue and White requests have separate source and run pointers. The original root remains open.

## 2026-12-05T03:25:25Z core development result

Run 47472016621 on 83aedd1d31a520c3e8be46090686e3c9f8ee27d7 compiled and audited 69 of 69 modules (326 of 326 requested names). Accepted declarations use the standard allowed axioms. Arithmetic or analytic conclusions remain scoped to their accepted statements. The development job recorded 0 direct failures. The other failed modules, if present, are identified individually in the original receipt. 0 accepted modules had nonempty compiler output. The unmodified artifact members, including actual compile and audit invocations, are under checks/run-47472016621/artifact, with provenance beside them. The complete original interval theorem remains IN_PROGRESS with one explicit cubic-density gap.

The complete finite abelian group signed-support classification is verified in this receipt. For every B3 subset A with at least four elements there exists a group element outside A+A−A. This finite result does not supply the coefficient-one upper bound in the original interval problem.

Additional accepted statements: W34VerifiedLowerBridge.root_iff_density_limits, W34RootLimsup.root_iff_upperLimit_one, W34SpreadReduction.root_iff_spreadUpper, W34FourierPeak.captured_arc, W34SeparatedRoot.root_iff_separatedUpper.

## 2026-12-05T03:26:51Z white development result

Run 47471126244 on ee25935b11f3e9a467eba67c35e228a15e33affd compiled and audited 8 of 10 modules (49 of 57 requested names). Accepted declarations use the standard allowed axioms. Arithmetic or analytic conclusions remain scoped to their accepted statements. The development job recorded 1 direct failures in W34WhiteUnrounded. The other failed modules, if present, are identified individually in the original receipt. 1 accepted modules had nonempty compiler output. The unmodified artifact members, including actual compile and audit invocations, are under checks/run-47471126244/artifact, with provenance beside them. The complete original interval theorem remains IN_PROGRESS with one explicit cubic-density gap.

## 2026-12-05T03:27:10Z white verification request

The authentic pinned White certificate compiled and all five of its audited endpoints passed. Its .olean was not included in the original text artifact, so this job rebuilds the same unchanged source at the previously successful 1800-second per-command budget. Only the directly diagnosed worker wrapper syntax has been corrected. The request contains 10 modules and 57 named audits. SHA256 38df8bd62fbfc051a5ed79033805e368e2d67f468a7d52d823575aa6799e0678. The preceding run 47471126244 was already terminal before this request. The root remains IN_PROGRESS with its one open cubic-density inequality. The same checkpoint saves RESEARCH_BOSE_SIMULTANEOUS_INTEGER_LIFTS.md, RESEARCH_BOSE_SIMULTANEOUS_CHAR_TWO.md, experiments/bose_char_two_branches.py, experiments/bose_char_two_branches.json, RESEARCH_WHITE_LOG_COEFFICIENT.md, RESEARCH_BOSE_GROWING_INDEX.md, RESEARCH_BOSE_FIVE_FIELD_COLORS.md as research material.

## 2026-12-05T03:27:58Z Algebra source checkpoint

The worker branch now contains the pending W34BoseMarginals, W34SimultaneousPencil, W34SimultaneousPacking, W34WhiteLogAlgebra sources, with a cumulative inventory of 163 modules and 894 named audits. They have been queued for a distinct algebra job after the current digit and residue verification. This commit leaves every active workflow manifest at its existing source.

## 2026-12-05T03:34:19Z Sharper remaining interval assertion

The excluded research skeleton now invokes the clean reduction W34SeparatedRoot.root_iff_separatedUpper (run 47472016621). Its single explicit placeholder is W34RootResearch.separated_upper of type W34SeparatedRoot.SeparatedUpper. The exact upstream type is derived from this still-open assertion. The file is absent from every development request and the source catalog. The original problem remains IN_PROGRESS, official_checked=false, without a submission PR.

The same checkpoint preserves the first-variation White logarithmic manuscript and the finite rook frequency analysis. W34MellinIntegral and W34MellinCauchy are staged as unverified analytic Lean candidates for the next independent job. Written results and finite numerical error terms do not discharge the interval coefficient-one upper bound.

## 2026-12-05T03:36:22Z core verification request

This request includes the exact import closure for the candidate late-record equivalence, the previously uncovered cyclic relabelling theorem and the newly staged finite algebra and analytic declarations. It leaves the active 12-module digit request and White request untouched. The request contains 33 modules and 171 named audits. SHA256 664b6184ecd0903a3e3d5ad7df546b5b7e89e3b3395fb8088a27443d9583154f. The preceding run 47472016621 was already terminal before this request. The root remains IN_PROGRESS with its one open cubic-density inequality. The same checkpoint saves audits/resync-20261205-0335z.json as research material.

## 2026-12-05T03:53:40Z white development result

Run 47473336520 on 488fddb55c24cf4372070d93348cf5e6bb7c83a7 compiled and audited 10 of 10 modules (57 of 57 requested names). Accepted declarations use the standard allowed axioms. Arithmetic or analytic conclusions remain scoped to their accepted statements. The development job recorded 0 direct failures. The other failed modules, if present, are identified individually in the original receipt. 1 accepted modules had nonempty compiler output. The unmodified artifact members, including actual compile and audit invocations, are under checks/run-47473336520/artifact, with provenance beside them. The complete original interval theorem remains IN_PROGRESS with one explicit cubic-density gap.

## 2026-12-05T03:53:40Z core development result

Run 47474196005 on d5148bba5512bdbb9dc5d6360d9ae03a9c0f63b2 compiled and audited 28 of 33 modules (145 of 171 requested names). Accepted declarations use the standard allowed axioms. Arithmetic or analytic conclusions remain scoped to their accepted statements. The development job recorded 3 direct failures in W34SimultaneousPencil, W34MellinIntegral, W34LateRecords. The other failed modules, if present, are identified individually in the original receipt. 1 accepted modules had nonempty compiler output. The unmodified artifact members, including actual compile and audit invocations, are under checks/run-47474196005/artifact, with provenance beside them. The complete original interval theorem remains IN_PROGRESS with one explicit cubic-density gap.

Additional accepted statements: W34VerifiedLowerBridge.root_iff_density_limits, W34RootLimsup.root_iff_upperLimit_one, W34SpreadReduction.root_iff_spreadUpper, W34FourierPeak.captured_arc, W34SeparatedRoot.root_iff_separatedUpper, W34FiniteRecords.root_iff_recordUpper.

## 2026-12-05T03:55:03Z core verification request

Recheck the late-record root reduction, the Mellin integral and two tactic diagnostics. The new modules calculate dyadic integral mass, finite additive difference bounds and the quartic Newton identity. The two manuscripts are written research. The request contains 52 modules and 285 named audits. SHA256 734831754b925d785c141f555174c25155aa1abce21246b36980b3a80ecb5f54. The preceding run 47474196005 was already terminal before this request. The root remains IN_PROGRESS with its one open cubic-density inequality. The same checkpoint saves RESEARCH_SHORT_DIFFERENCES_AND_MATCHINGS.md, RESEARCH_ETALE_QUARTIC_BOSE_SINGER.md as research material.

## 2026-12-05T05:34:49Z Gap bounds and checker repairs

The original core run 47475839679 accepted 236 named declarations in 40 modules, including the finite relative and translated-interval difference bounds and the Newton fourth-power identities. All 291 original members are in checks/run-47475839679/artifact and the original ZIP digest is dbd33825df7511d8ec939591b2f332893dee6a0af157eb8c9fb2c67141d722d2. Four modules failed directly. The revised late-record argument supplies positivity of the regularization term, the Mellin estimate uses the pinned global integral lemma and expands its pointwise integrand, and the signed expansion specifies the finset coercion. The positive-gap definition is marked noncomputable and a redundant tactic was removed from the already accepted translated-window proof. The revised checker request has 52 modules. The coefficient-one interval theorem still has one explicit open step in the excluded skeleton.

## 2026-12-05 05:41:47 UTC Reflected-root density at the scalar threshold

The new written argument proves that, at scalar saturation, at least 3/5 of the limiting root intensity consists of zeros shared with the reflected conjugate, counting multiplicity. A sharper bound is the integral of the reciprocal of the spectral occupancy weight in the manuscript. The result uses a bandlimited interpolation operator and stationarity to control the density of unmatched zero jets. It strengthens the previous qualitative common-zero obstruction. The interval conjecture remains open.

## 2026-12-05T05:47:07Z Late-record root reduction verified

Run [47484572034](https://github.com/tharunekam/math-work/actions/runs/47484572034) compiled and audited 249 named declarations in 44 of the 52 requested modules. In particular, `W34LateRecords.root_iff_lateUpper` reduces the exact upstream interval conjecture to the late-record inequality stated in `ProofSkeleton.lean`. The signed difference expansion, positive prefix estimates and Mellin Cauchy bound also passed. Eight modules failed, five through imports. This checkpoint corrects the three first-order failures and the Mellin sequence-focus style warning. All 303 original artifact members were checked against their Git blob hashes. The root remains open with one placeholder in the excluded skeleton.

## 2026-12-05T06:00:13Z Record perturbations and oriented pair-sum chains

For every admissible binary labeling of the marks at a regularized prefix record, shifting the marked labels left must identify different original triple sums. Their difference equals their difference of mark totals and lies between one and three in absolute value. The residual supports of such near-collisions connect the two extremal integer endpoints. Moreover every subset containing at least four-fifths of the labels has a pair of distinct triple sums at distance at most three. Otherwise the integer map x ↦ ⌊x/2⌋+1 realizes the subset as a B₃ set in [1,⌊N/2⌋+1], contradicting the late-record comparison. The second source gives the two oriented counts of consecutive shifts b−a,c−b in the pair-sum set of a strong B₃ set; their exact values are |A| and 1. These sources have 17 named declarations awaiting verification. The last verified root skeleton still has its single late-record inequality open.

The accompanying exact signed three-lag identity was tested on all 6,588 ordered distinct triples in 600 finite strong B₃ sets. The written Fourier identity and finite checks are stored beside the two Lean sources. The identity leaves the coefficient-one bound open.

`W34ThreeLags` adds the three-shift analogue. For four distinct labels the forward starts comprise a full translate of A and the reverse starts are empty. The development checker request audits 304 declarations in 55 modules, including the 19 new declarations. These proofs remain unverified until the runner returns a receipt.

## 2026-12-05T06:18:21Z Short-gap density upper bound verified

Pinned checks 47485609263 and 47487047273 each compiled and audited 270 declarations in 48 modules. In particular `W34ShortGapMaximum.positive_window_bound` bounds twice the number of distinct positive differences up to T by T+1+2 f(T,3) for every finite strong B₃ set. The endpoint variation and two Mellin kernel modules passed. Their complete original ZIPs, exact receipts and compiler diagnostics were preserved in commit b139484d6ce5ed2ea6b2bb8ca67e9cb8746a4f85. The failing quartic integral applications, cutoff limit, integer label perturbations, and image binder of the ordered pair sums have been corrected. A new source sums the two ordered-chain counts over all distinct triples. Request c6965e868477b098245ceca4934c9419332f0327 contains 56 modules and 305 named audits. The excluded late-record inequality for the interval root remains open.

## 2026-12-05T06:29:46Z Exact root reduction with binary perturbations verified

Run [47488192967](https://github.com/tharunekam/math-work/actions/runs/47488192967) audited 295 named declarations in 52 modules. It checked the exact theorem `W34RecordPerturbation.root_iff_markedUpper`, the connectivity of residual near-sum witnesses between the extremal endpoints and the obstruction in every subset of size at least four-fifths of the maximum. The two-shift counts |A| and 1 and the three-shift forward and empty reverse start sets also passed. The projected stationary shared-zero intensity now has rigorous written bounds on both sides in `RESEARCH_REFLECTED_ZERO_INTENSITY.md`. The official interval theorem remains open with one excluded placeholder. The next development check repairs the integral continuity and cutoff limits and the cast in the aggregate pair-sum count.

## 2026-12-05T06:41:35Z Exact aggregate correlation verified and third compression moment computed

Run [47489275461](https://github.com/tharunekam/math-work/actions/runs/47489275461) compiled 54 of 56 modules and audited 299 of 305 named declarations. These include the exact aggregate ordered pair-sum discrepancy and the reciprocal logarithmic Mellin budget. The original archive and all warnings and errors remain in commit f949e797fee708a97a8eb5e9c0fbae8b32ebc26d. The next manifest repairs the pointwise reflected integrand in the annulus proof and exposes the pointwise function division in the cutoff limit. The written saturation analysis computes the complete third spectral moment of the compressed multiplication operator and yields a common zero intensity strictly greater than 0.6749 using the existing numerical upper trial for the scalar constant. The interval root remains open.

## 2026-12-05T06:50:29Z Complete pinned 305-declaration closure verified

[Run 47490332982](https://github.com/tharunekam/math-work/actions/runs/47490332982) compiled every one of the 56 requested modules and passed all 305 axiom audits. The two-sided annulus bound and exact positive-half-line Mellin kernel integral π both passed along with every previously audited finite statement. The only axioms reported were `Classical.choice`, `propext`, and `Quot.sound`. Lean version 4.33.1 and Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474 are recorded in the original receipt at commit ba30f04ff5c18d8b32022289717c7df9aaa9fbcd. Its SHA256 is ce1e35e181fa48410f69931902ca54217d395f512ca62924e220ced9c38171d4 and the original ZIP digest is 01d305381618a9665b0f8b4a65ff019f455bda02a4f497238c84daaeba2f0d90. Four unused simp arguments were reported in the aggregate ordered-chain proof. The new manifest removes them for a warning-free rerun. The root skeleton remains separate with the single conjectural coefficient-one goal `W34RecordPerturbation.MarkedUpper`. Registry workflow 47490423184 renewed generation 2 through 08:13:49.185294 UTC.

## 2026-12-05T06:54:11Z Recover the four remaining historical digit and residue modules

Registry and artifact reads show the original 12-module check 47471257656 was cancelled during compilation and left no artifact. The cumulative catalog comparison located 26 declarations in four older residue encoding, digit-box and signed residue-window modules without a passing current source receipt. Re-dispatching the original 12-module closure with a two-minute per-tool timeout preserves diagnostics even when an individual proof times out. The independent 305-declaration warning-clean rerun remains active.

## 2026-12-05T07:06:25Z Clean worker closure and three historical repairs

The original ZIPs for 47491112136 and 47491346823 were independently downloaded and verified against GitHub's SHA256 metadata. The first checked all 305 declarations in 56 modules with empty worker compiler output. The immutable upstream lower-bound dependency emits one docstring warning and two deprecation warnings. The second verified all five original residue-encoding assertions and diagnosed a slow proof of the explicit cyclic codes, an induction rewrite in the digit packing proof and implicit domains in the integer-label casts. The replacement decoder explicitly lists distinct sorted triple sums modulo 13 and 30 and checks just 27 or 64 concrete ordered triples. The two historical runner families are now both recognized by the archive verifier. New Lean development source proves that complementary half-roundings force two disjoint collision sets on every large subset of a late-record maximizer. The strengthened finite statement enters the core audit as three further declarations. One conjectural interval-root inequality remains.

## 2026-12-05T07:20:15Z Historical catalog fully checked at current source and import hashes

The complete current catalog audit at [coverage-current-sources-20261205T0720Z.json](checks/coverage-current-sources-20261205T0720Z.json) covers all 183 modules and 976 named declarations. Each module appears in one original pinned checker receipt with every transitive worker import at its current source hash and every named axiom audit, with no unverified modules. This count combines receipts and does not claim a single 183-module build. The core run [47492386541](https://github.com/tharunekam/math-work/actions/runs/47492386541) passed 57 modules / 308 declarations; historical digit and residue run [47492386646](https://github.com/tharunekam/math-work/actions/runs/47492386646) passed 12 / 91. All worker compile logs were empty. The unchanged canonical lower dependency had four style/deprecation messages in the final core run. Full original ZIPs and receipts are in the run directories. The large-subset complementary-rounding theorem is verified. The separate exact interval-root skeleton retains one unresolved conjectural inequality. Two written results identify the complete individual four-label matching distribution and the joint marked law of arbitrary fixed matching trees on typical small shifts.
