# MO316208: cross-core exact degree obstructions and direct-extension research

Supplement to immutable direct-extension checkpoint 08eb28b9646b829f7c75a5b08e319c40b0b273ae. Generation 13, run w09-20261205t0423z-core-search. No full physical cap or original theorem obtained.

## All admitted cores at widths 50, 58, 66

The main Q-cap search now varies the fixed core rather than growing only the old C90/C110 catalogues. The model is transcribed from the immutable support inputs at 213400c2056fabe2ff3420fd40be131930b3365d: cleanup/mo316208-upper-cap-support-998114cb/triage-upper/port_filter.py, eight-corrections.json, and cap-search/any_circuit_search.py. Original core is -1; six stored alternatives are 0..5. For each width C in {50,58,66,74}, enumerate even shifts 0..C and even sinks from the available outgoing labels; reject incompatible degrees, malformed fixed chains, or cycles. Check the mixed core residues using Fraction.

At each width generate a single universal high-high neutral-row catalogue on all Q front slots, then restrict rows by the remaining slots for each fixed model. Unlike the old fixed-core enumerations, this does not require enumerating a new neutral row universe for every core, shift, and sink. For a fixed doubled midpoint, enumerate disjoint halves of all legal distinct directed arcs with distinct absolute spans, joining sums of signed reciprocal residues modulo 2^61-1. Exact arbitrary-precision products verify each candidate and proper subset. Removing decomposable rows is valid: a neutral row partitioned into smaller neutral subrows uses exactly the same slots. Excluding opposite orientations of the same pair is necessary for a Hamiltonian path, since they form a directed 2-cycle. At fixed midpoint, distinct absolute spans also guarantee distinct tail and head slots. Odd midpoint groups have even arity by the parity argument in REPORT.md. Python independently checks exact rational neutrality and distinct tails/heads of every retained row. The code assumes all spans <256 and per-pole arc counts <256, as satisfied by these four widths.

Degree cover is a necessary relaxation of the actual path model. Ignore all contracted-chain connectivity restrictions in the residual rows, making the negative result stronger within this restricted row domain. Remove rows touching occupied slots. Every slot with only one incident row forces that row; if a required slot has no incident row, no cover exists. For survivors, the exhaustive exact-cover recursion branches on every incident available row of a minimum-degree uncovered slot. The available row set is determined by the occupied slots, hence memoization by remaining slots is sound. A node budget yields LIMIT, not EXHAUSTED. No numerical MILP is used for these obstructions.

| Width | Exact raw rows | Admitted models | Forced contradiction | Exact exhausted | Limited | Unsearched |
|---:|---:|---:|---:|---:|---:|---:|
|50|1113|306|306|0|0|0|
|58|4118|746|539|207|0|0|
|66|12387|1424|105|1319|0|0|
|74|30316|2270|0|18|2|2250|

All 2,476 admitted models for C=50,58,66 have no degree cover in the residual arity<=8 family, including decomposable unions of those neutral rows. This is an exact computational exclusion in a specified finite model, not an unrestricted cap impossibility. At C74, 18 additional models exhausted; two cases remain LIMITED after 20,001 visits each (original core shift0 sink2 and core1 shift0 sink2). 2,250 models at C74 were not searched beyond initial forced propagation. Total 47,934 rows checked, 4,746 core variants screened; 2,494 restricted models excluded. Total recursive visits including repeated limited cases: 147,348. The wider all-arity construction problem is open. Do not repeat already exhausted models without materially altering the mathematical family.

## Another elementary obstruction for induction

Replacing a single edge a->b by a path through only new labels greater than max(a,b) cannot preserve its translated reciprocal-square-difference cost identically in the translation variable. The old simple pole is at -(a+b)/2. Every new edge has at least one new endpoint, and both endpoint offsets are at least min(a,b), so every new doubled midpoint is strictly greater than a+b. The rational sum of new costs is therefore regular at the old pole, whereas the old edge cost has a nonzero residue there. Thus a single-edge translated substitution of this form is impossible for any positive number of new vertices. It does not rule out simultaneous replacement of several edges or non-translation-invariant constructions.

The first checkpoint establishes the parity obstruction for all single-ended append blocks and the exact all-arity finite obstruction for extreme endpoint blocks through length 48, with independent exact LCM enumeration, exact cover replay, and an explicit integer separating functional at length 40. A further exploratory two-ended degree search at r=0,q=1 exhausted 18 odd widths 13..47 with arity<=8; the earlier even cases remain restricted too. These exploratory two-ended results are secondary, not the basis of the main exclusion.

## Reproduce

Compile enum_raw.cpp with g++ -O3 -std=c++17. Run python core_models.py 50 58 66 74; for C in 50 58 66 74 run ./enum_raw 8 < core-raw$C.txt > core-rows$C.txt. Then python core_screen.py 50 58 66 74 and python core_deep.py 58 66 74. The deep pass skips exactly exhausted models and increases the limit only for the four previously limited C74 models. core-receipt.json records SHA256 of the actual generated model, row and result files; these generated large files are reproducible from the saved sources rather than bundled. Equal-key ordering can depend on the C++ implementation; counts and exact row sets are the mathematical invariant.

## Remaining work

This is a restricted degree obstruction and analytic induction obstruction, not the requested full original theorem. No Lean compiler or separate high-effort reasoning agent was available in this execution. No official checker was run for the new partial results. Next try a wider or less restricted physical core, neutral rows beyond arity 8, a nontranslated multiedge induction, or new cap mechanism. If a complete cap is found, independently reconstruct the uncontracted graph, all 48 full Hamiltonian paths, prefix and exact original Lean proof. Existing canonical MO121687 acceptance and MO503885 PR179759 pending status unchanged. No new submission or verified cash prize.
