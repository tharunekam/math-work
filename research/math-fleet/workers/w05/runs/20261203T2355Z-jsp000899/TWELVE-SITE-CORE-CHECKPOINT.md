# Checkpoint 16: a twelve-site core and new all-cardinality arithmetic families

**The original JSP-000899 / Erdos1082.erdos_1082.parts.i remains open in this work. The full eighteen-site case also remains open.** This checkpoint contains completed partial proofs, independent reviews and exact replay receipts. No original-target Lean proof, prize submission, upstream solution PR, merge, award or payment is claimed.

## The first open cardinality now has a twelve-site seven-distance core

The [thirteen-cycle theorem](resume_20261204/matching_rigidity/c13_eight_distances.md) proves that a diameter thirteen-cycle with at most eight positive distances must be a regular thirteen-gon. In an eighteen-site eight-distance configuration that regular polygon violates the already proved populated-circle obstruction. Combined with checkpoint15's cap of thirteen diameter endpoints, every remaining diameter graph has a vertex cover of size at most six. Removing it leaves at least twelve sites with at most seven positive distances.

The thirteen-cycle proof uses the ranks of one-, two- and five-step chords. There are at most three boundary-side angles. For two angles, coprime counts summing to thirteen give an exact unit-circle parameterization; all189 cyclic words reduce to regular, flat, coincident or nine-distance cases. For three angles, strict chord monotonicity reduces61,278 dihedral words to52. All88 rank assignments lead to33 rational systems. Exact resultants, denominator checks and Sturm counts exclude34 projected factors, including12 final tests using the angle sum. No NLSAT result or floating-point tolerance is used.

Root independently compiled and replayed the three verifiers. Another reviewer independently enumerated the cyclic words by a different recursion and reproduced the identical52-word list. [Independent audit](resume_20261204/concurrent_review/c13_eight_distances_audit.md) · [Root review](resume_20261204/review/c13_root_review.md) · [Exact root receipt](resume_20261204/review/c13_root_replay.json)

This is a necessary core, not a classification or exclusion of every twelve-site seven-distance configuration.

## Additional thirteen-endpoint leaf graphs excluded

The [leaf-side theorem](resume_20261204/matching_rigidity/thirteen_leaf_sides.md) treats odd diameter cycles with attached leaves at exactly thirteen endpoints. All six-step chords have one of the two greatest lengths, D or H, and the only other diameter edges have step five. Parent-circle arcs give thirteen positive side angles summing to pi. If only two side values occur, a common H connector fixes the unordered angle pair across each shorter diameter.

The exact verifier checks all30 possible cycle-and-leaf shapes, with20,522 admissible binary side words. Its Laurent closure, reciprocal factorization and exact field calculations leave no physical branch. Full two-side coverage follows for the unique five-cycle/eight-leaf shape and six of ten seven-cycle/six-leaf shapes, excluding those configurations outright. The remaining four seven-cycle patterns, higher odd cycles with more side values and all thirteen-endpoint forests are not excluded here.

[Independent audit](resume_20261204/concurrent_review/thirteen_leaf_sides_audit.md) · [Root review](resume_20261204/review/thirteen_leaf_root_review.md) · [Exact root receipt](resume_20261204/review/thirteen_leaf_root_replay.json)

## Galois-conjugate palettes satisfy the bound for every cardinality

The [extremal specialization theorem](resume_20261204/global_forcing/galois_extreme_palette.md) bounds a squared-distance color by n edges whenever a real specialization of the palette ring makes that color a positive maximum or negative minimum, with every label remaining nonzero. The specialized Gram matrix still has rank at most two. A positive-definite realization gives the ordinary diameter-edge bound n. In the indefinite plane XY, maximal positive edges run between two disjoint extremal antichains. A strict cross-difference inequality orders these edges in a rectangular grid and bounds them by n-1. Rank-one realizations are handled separately.

Consequently, if the actual squared palette lies in a positive scale times one Galois orbit of a totally real algebraic number, each color can be taken to the largest positive conjugate. Every color then has at most n edges. Counting all n(n-1)/2 pairs gives at least floor(n/2) colors. This all-cardinality theorem needs no bound on degree or multiplicative rank, no integrality and no assumption that every conjugate is positive. It allows a subset of the orbit. The proof in fact tolerates original or specialized collinearities, although the prize target only asks for general position.

Arbitrary palettes need not have these extremal specializations. Every putative counterexample has an overfull color which cannot pass this test. [Independent audit](resume_20261204/concurrent_review/galois_extreme_palette_audit.md) · [Root review](resume_20261204/review/galois_extreme_root_review.md)

## Direction rank, CM units and split primes

The [direction theorem](resume_20261204/global_forcing/finite_rank_directions.md) supplies a structural result under a different hypothesis. Let r be the multiplicative rank, modulo torsion, of ratios of doubled edge directions. A three-anchor six-term equation, the original Evertse--Schlickewei--Schmidt unit-equation theorem and an explicit classification of its one-parameter fibers show that sufficiently many sites must lie on a circle together with its center. In that geometry the desired global distance bound holds.

An explicit cutoff is B(r)=5K(r)+32, where K(r)=ceil(1218 exp(3*30^15*(3r+1)))+3. This is extremely large. The existence of some finite rank for every finite set does not prove the original inequality: that rank can grow with the number of sites. The torsion case is related to Laczkovich's established rational-angle theorem, cited in the proof, and no priority claim is made. [Independent audit](resume_20261204/concurrent_review/finite_rank_directions_audit.md)

The [CM-unit theorem](resume_20261204/global_forcing/cm_unit_directions.md) applies this structure to normalized totally positive unit squared lengths in a totally real field F. An indefinite real embedding already gives a pin seeing n-1 distances. Otherwise the orientation field is CM, all pair differences are algebraic units, and their doubled directions are roots of unity. The normalized sites descend to the cyclotomic field generated by those directions.

The proof also gives an exact all-cardinality result when [F:Q]<=9, with no bound on ordinary unit rank. Equal principal ideals of three cyclotomic direction differences prohibit nontrivial2-power quotients at any pin. The resulting odd-part bound leaves just root orders34,38,42,54 above the already checked small cardinalities. Prime-power spoke restrictions handle three of them; order42 reduces to distinct residues in F7 and is impossible at eighteen sites. For arbitrary field degree, the unit theorem gives the bound above B(0), retaining an intermediate finite gap.

For totally positive S-unit palettes the same method bounds direction rank by k, the number of support primes splitting in the CM orientation extension. Inert and ramified support primes do not contribute to this rank. This gives the bound above B(k), not a general unrestricted result. [Independent CM audit](resume_20261204/concurrent_review/cm_unit_directions_audit.md) · [Root review of both direction arguments](resume_20261204/review/direction_unit_root_review.md)

## Strict rational true-length corollary

The prior rational true-length result strengthens to at least floor(n/2)+1 global values for every n>=4. Equality in the half bound would make every site a diameter endpoint and force one of the published convex equality polygons. Their first-to-second chord ratio is irrational. The small four- and six-site exceptions are handled separately: an exact62-mask Gram determinant calculation rules out rational true lengths in a two-distance quadruple, and the published exceptional hexagon contains such a quadruple. [Proof](resume_20261204/concurrent_review/strict_rational_lengths.md) · [Root review and observed exact output](resume_20261204/review/strict_rational_root_review.md)

This again concerns true lengths, not arbitrary rational squared lengths.

## Verification, ownership and continuation

The seven earlier partial Lean sources and their successful receipts remain unchanged. Checkpoint15 resolved the real helper's slow reproduction with an actual exit0; the earlier timeouts remain historical. This checkpoint adds ordinary mathematical proofs and exact algebraic checks, not new full-target Lean claims.

A [fresh target audit](resume_20261204/review/target_reaudit_0700.json) found no open exact-ID Justin PR and confirmed Open / Lean No / Eligible No in the live catalog. No fixed historical bounty is listed. This cannot exclude private work by others. The live operations generation2 and W05 worker-only generation17 are the authoritative internal ownership controls; both were renewed after a temporary full-volume incident. Only root-owned, reproducible payload and superseded control serializations were cleared; committed proof artifacts and pinned runtimes were retained.

The active geometric work is on the remaining seven-, nine- and eleven-cycle leaf patterns and thirteen-endpoint forests. The global work seeks a contradiction for palettes outside the proved field and direction classes. A complete original mathematical solution is still required before the Justin submission and formal acceptance process can begin.
