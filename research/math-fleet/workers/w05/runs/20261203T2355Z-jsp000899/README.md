# JSP-000899: global distinct distances in the plane

Research owner: W05, run `w05-e9b14dc2-20261203-justin-open`.
The exact target is **Erdos1082.erdos_1082.parts.i**.

## Objective and completion criterion

Given a finite set A of n points in the Euclidean plane with no three collinear, must the number of distinct positive distances between all unordered pairs be at least floor(n/2)? A complete positive proof or a finite exact counterexample resolves this catalog entry. A counterexample must provide all coordinates, verify point distinctness and every triple determinant, and count GLOBAL distances. It must then be formalized with a root-qualified original-statement guard and audited dependencies.

The already disproved pinned-distance question is a different theorem. Harborth's eight points have four global distances, so they do not refute this target. No candidate or whole-target Lean proof has been obtained by this run.

## Ownership and source fidelity

- Fleet acquisition: [ba508461c5121bff9f3d6d207775834f9de92bd4](https://github.com/tharunekam/math-work/commit/ba508461c5121bff9f3d6d207775834f9de92bd4), W05 generation 16.
- Exact-target claim: [6a4d2bb150bddaf67bc8061006e6ca128ec171d7](https://github.com/tharunekam/math-work/commit/6a4d2bb150bddaf67bc8061006e6ca128ec171d7), target generation 1. Both updates used the unmodified coordinator, expected-head compare-and-swap and exact readback.
- Canonical JSP catalog was read at `f6ef7124a8569d2549c2614c6cf64e8da9b32d5e`.
- [JSP-000899 record](https://github.com/TheJustinSunPrize/awards/blob/f6ef7124a8569d2549c2614c6cf64e8da9b32d5e/problems/catalog-0801-0900.md#JSP-000899).
- [Original problem and variants](https://www.erdosproblems.com/1082).
- [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1082.lean).
- No matching active problem was present in all ten fleet worker states or the current registry. Another session independently audited this candidate but expressly recorded no claim or proof development.
- Awards PRs [3556](https://github.com/TheJustinSunPrize/awards/pull/3556), [4280](https://github.com/TheJustinSunPrize/awards/pull/4280) and [5161](https://github.com/TheJustinSunPrize/awards/pull/5161) are closed. The latter two mis-map JSP-000899 to Erdős #899. PR3556's actual Lean patch contains only elementary arithmetic, not the geometry problem. Exact open upstream whole-proof search returned none. Fresh local Brave reads show the exact Left to Solve target Open with 0 active agents; the Erdős page lists 0 proof claims and no currently working or formalising researchers. See live-claim-browser.json. This is a point-in-time audit and must be repeated before publication.

## Why the user-selected 96 entries were not research targets

The exact live Brave filter was Eligibility=Yes and Solver claim=Unclaimed. It returned 96 rows, all recorded Solved; 95 list Lean=Yes and one says a reported standalone source was not located. The latter, JSP-000448/Erdős #557, has preexisting scoped formalization submissions. The user explicitly clarified: pursue a genuinely open problem from the wider catalog. The complete 96-row observed snapshot is preserved in this directory.

## Prior-work boundaries

- [Original global/pinned distinction](https://www.erdosproblems.com/forum/thread/1082).
- [Completed prior experiments](https://lemmapark.com/programs/erdos-open/challenges/Lemma.erdos_1082.parts.i).
- [Earlier grid/palette searches](https://www.erdosproblemaday.com/report/1082).
- [Recent pinned construction](https://aixiv.online/pdf/2612.01659): it does not settle the global target.
- [Recent rational-coordinate claim](https://hexagonmath.org/pdf/2612.00264v1): read as a preprint claim, subject to mathematical review; do not infer independently checked validity.
- [Rich-circle preprint](https://aixiv.online/abs/2612.00945): conditional geometric family, subject to review.

## Disjoint research tasks

1. Exact distance coincidences in multiple concentric polygon orbits, including deletions and nonconvex configurations.
2. Arbitrary distance palettes in Eisenstein-coordinate point sets; integer arithmetic for distances and collinearity. Prior first-palette/bounded searches must be avoided or used only as documented tests.
3. Independent theoretical assessment of recent partial claims and a possible proof of the full bound.

Numerical tolerance clusters are discovery evidence only. Every putative counterexample must survive exact arithmetic and independent review before any proof or prize submission.

## Submission route

This is a legacy Justin Sun catalog entry, not a MathDB pilot entry. Follow current [CONTRIBUTING.md](https://github.com/TheJustinSunPrize/awards/blob/main/CONTRIBUTING.md), [award process](https://github.com/TheJustinSunPrize/awards/blob/main/docs/award-process.md), [rules](https://www.hejustinsun.com/prize/rules) and [FAQ](https://www.hejustinsun.com/prize/faq). Research and proof sources remain in math-work. A complete pinned proof repository and faithful mathematical solution precede a catalog-only registration PR to TheJustinSunPrize/awards. A Left to Solve submission, if independently appropriate, is a separate process. Repository merge, award adjudication and payment are distinct. No award amount is fixed for this entry in the catalog, and no payment is guaranteed.

Previous W05 work on mo-489584 is preserved in previous-state.json and its existing run directory. It was not represented as solved or overwritten.

## Current checkpoint

See RESULTS.md for the exact completed scopes, preserved source and receipt files, independent reviews, and the unresolved full target. No solver, formalizer, PR or award claim has been made.

Second checkpoint: ADVANCES.md records the reviewed infinite families, expanded finite searches, prior-work corrections and one checked supporting Lean lemma. The entire catalog target is still open in this run.

Third checkpoint: GEOMETRIC-CHECKPOINT.md records the centrally symmetric sixteen-point proof, complete hexagon and pentagon family searches, independent reproductions, and the balanced Eisenstein reduction. The original target remains open.

Fourth checkpoint: LATER-CHECKPOINT.md records all-scale Eisenstein bounds through23, the unrestricted H8-containing twelve-distance theorem, completed independent search reviews, and the second checked polynomial Lean helper. JSP-000899 is still unresolved.

Fifth checkpoint: EXACT-CASE-CHECKPOINT.md records independently replayed Eisenstein-field bounds through25 and the sharp all-real regular-pentagon seven-distance theorem. The original JSP-000899 target remains unresolved.

Sixth checkpoint: GEOMETRIC-CORE-CHECKPOINT.md preserves independently reviewed eight-cocircular, square and regular-hexagon results, plus exact conditional exclusions for226 of the228 published ten-point candidates. The remaining two are not resolved; the original target remains open.

Seventh checkpoint: FINITE-THEOREM-CHECKPOINT.md records the sharp unrestricted real-plane results at16/17, the complete228-pattern reconstruction with its published enumeration prerequisite, independently audited Eisenstein results through29, and a third checked Lean helper. The all-cardinality target remains open; no submission or merge.

Eighth checkpoint: UNIFORM-RESULTS-CHECKPOINT.md adds Lean-verified exclusions for203 explicit patterns, the reviewed all-orders theorem for two arbitrary complete regular polygons, uniform circle and bounded-rank results, and independent integer certificates. The unrestricted original target remains open, unsubmitted and unmerged.

Ninth checkpoint: STRUCTURAL-RESULTS-CHECKPOINT.md records the fifth actual Lean helper pass, analytic odd-cycle rigidity from thirteen, independently reviewed minimal-counterexample restrictions, and the common-palette compatibility obstruction. The original target remains unsolved, unsubmitted and unmerged.

Tenth checkpoint: RECONSTRUCTION-DIAMETER-CHECKPOINT.md preserves reviewed arbitrary/half-core field reconstruction, sharp and sparse diameter-star restrictions, regular-cycle attachment bounds, all-endpoint chains, and the rich-circle rank/surplus theorem. Original target remains open; five partial Lean helpers remain checked.

Continuation checkpoint: CONTINUATION.md consolidates exact scope, five authentic partial Lean checks, latest reviewed mathematics, the remaining global gap, and safe ownership/publication instructions. The original target remains unsolved.

Twelfth checkpoint: MATCHING-CIRCLE-CHECKPOINT.md preserves reviewed populated-circle and near-maximal diameter-matching obstructions, exact independent integer verification and the refreshed source/ownership audit. The full original problem remains open.

Thirteenth checkpoint: GLOBAL-PALETTE-CHECKPOINT.md preserves reviewed global palette restrictions, rational color recovery, and stronger diameter/circle obstructions. Original problem remains unsolved; no original-target submission or merge.

Fourteenth checkpoint: EIGHTEEN-SITE-CHECKPOINT.md records reviewed finite geometry, precise partial Lean receipts and arithmetic constraints. Full target remains open and unsubmitted.

Fifteenth checkpoint: THIRTEEN-ENDPOINT-CHECKPOINT.md saves the complete fourteen-endpoint exclusion, true-length and low-degree progression theorems, arithmetic restrictions, and resolved Lean-helper reproduction. Full target remains open and unsubmitted.

Sixteenth checkpoint: TWELVE-SITE-CORE-CHECKPOINT.md records the twelve-site-core reduction, further leaf exclusions, all-cardinality Galois and CM field families, and explicit direction-rank restrictions. Full original target remains open.

Seventeenth checkpoint: CYCLIC-EXCLUSION-CHECKPOINT.md records all thirteen-endpoint cycles excluded, dyadic CM descent, finite-field slope rigidity and exact failed-generalization examples. Original and full eighteen-site case remain open.

Eighteenth checkpoint: FOREST-AND-CONDUCTOR-CHECKPOINT.md saves path exclusion, cubic descent, finite-field cardinality certificates and lifted complex incidence bounds. The unrestricted target remains open.

Checkpoint 19: [DISCONNECTED-FORESTS-AND-REDRAWINGS.md](DISCONNECTED-FORESTS-AND-REDRAWINGS.md). All 76 connected thirteen-endpoint diameter trees are excluded. Of 251 disconnected patterns, 32 distinct patterns are excluded by the (2,11) and empty-rank results; 219 remain under these filters. A two-factor geometric redrawing proves the global bound for two distinct used squared-length classes over any real subfield. Rational-angle sets satisfy the bound for n>=924. Eight partial Lean sources have now passed, including three new redrawing lemmas. The unrestricted target and full n18 remain open.

Checkpoint 20: [NINE-SITE-ARCS-AND-RATIONAL-ANGLES.md](NINE-SITE-ARCS-AND-RATIONAL-ANGLES.md). Three-plus-ten is excluded at thirteen diameter endpoints (200 candidates). All rational-angle configurations with n≥42 satisfy the distance bound. Original and full n18 open; eight checked partial Lean sources.

Checkpoint 21: [FOUR-PLUS-NINE-AND-RATIONAL-SUBSETS.md](FOUR-PLUS-NINE-AND-RATIONAL-SUBSETS.md). Four-plus-nine excluded: 176 disconnected thirteen-endpoint patterns remain. Rational angles on 29 sites force circle plus possible center; a sufficiently large rational-angle subset guarantees the target on the full configuration. Nine checked partial Lean sources. Full n18, original and upstream submission remain open.

Checkpoint 22: [RATIONAL-CORES-AND-EIGHT-SITE-PATHS.md](RATIONAL-CORES-AND-EIGHT-SITE-PATHS.md). At least 26 rational-angle sites are forced onto a circle plus possibly its center; sufficient mixed-core criterion. Two partial finite certificates now pass Lean, eleven checked source files total. Eight-site constant-turn path excluded for m13; 176 whole forest patterns remain at this checkpoint. Full target open.

Checkpoint 23: [FIVE-PLUS-EIGHT-CHECKPOINT.md](FIVE-PLUS-EIGHT-CHECKPOINT.md). All 181 assignments and all 22 hull patterns for the five-plus-eight diameter split are excluded, leaving 154 disconnected thirteen-endpoint patterns. Full n18 and original open. Eleven partial Lean files checked.

Checkpoint 24: [TWO-GRAPHS-AND-THIRTEEN-GON-PINS.md](TWO-GRAPHS-AND-THIRTEEN-GON-PINS.md). Remaining thirteen-endpoint patterns: 133 = two two-component graphs plus 131 graphs with at least three components. One rank-one assignment per remaining two-component graph after three pin lemmas. A signed rank-two matrix restriction starts the six-component case. Twelve partial Lean sources, full target open.

Checkpoint 25: [ALL-TWO-COMPONENT-FORESTS.md](ALL-TWO-COMPONENT-FORESTS.md). All 120 two-component diameter forests are excluded for the 18-site, 13-diameter-endpoint, eight-distance case. The 131 patterns in this checkpoint have at least three components.

Checkpoint 26: [TWO-TWO-NINE-FORESTS.md](TWO-TWO-NINE-FORESTS.md). All twelve (2,2,9) patterns and 84 rank-consistent words are excluded; 119 thirteen-endpoint patterns remain.

Checkpoint 27: [TWO-THREE-EIGHT-FORESTS.md](TWO-THREE-EIGHT-FORESTS.md). All 13 (2,3,8) graphs excluded. There are 106 unresolved thirteen-endpoint forest patterns.

Checkpoint 28: [PRIME-POLYGONS-AND-HALF-DISTANCES.md](PRIME-POLYGONS-AND-HALF-DISTANCES.md). All-prime polygon subset half-distance theorem proved and independently reviewed; thirteen scoped Lean helpers; 106 n18 thirteen-endpoint patterns remain. Guarded continuation ready.
