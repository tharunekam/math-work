# Checkpoint 8: Lean-verified geometric exclusions and uniform family theorems

## Actual Lean result

**Lean 4.33.1 verified that each of 203 explicit ten-point distance patterns forces a collinear triple in every injective real Euclidean realization.** The proof uses the actual Formal Conjectures `NonTrilinear` definition. It checks the finite certificates by kernel reduction, with no added axiom or native-decide escape. Equal colors are required to give equal distances; further coincident colors are allowed. The source is [BisectorPatterns.lean](lean/BisectorPatterns.lean), SHA-256 `8ea623f3a5301efc72df50614e53dd22e00032508692bba76a5c2637080c8c3b`.

The [authentic checker receipt](lean/bisector-checker-receipt.json), SHA-256 `36de6afb840009db550b9e63a2fb640fc8b7b1160e884f2a4d2c9cf4ef1c06b8`, records exit zero, warnings as errors, empty standard error, the pinned Lean/FC/mathlib revisions, and the axioms of six reported declarations. Five use only propext, Classical.choice and Quot.sound; the list-length declaration uses only propext. The [independent semantics review](lean/bisector-review.md) and [data audit](lean/bisector-data-audit.json) connect every embedded pattern and pair index to the original reconstruction.

This is the fourth checked Lean helper file in the run. It does **not** prove the other twenty-five pattern exclusions, the complete sixteen-site theorem, the published enumeration's completeness, or the original all-cardinality target. The sharp ordinary real-plane results at sixteen and seventeen and the field-restricted result through twenty-nine remain as recorded in checkpoint 7.

## Independently reviewed uniform mathematical results

1. **Two complete regular polygons, all orders and placements.** Their union satisfies the half-distance bound whenever no three distinct sites are collinear. Centers, radii, orientations, orders and common vertices are unrestricted within this family. The [proof](two_complete_polygons/proof.md) combines Fourier and torsion arguments with a finite residual whose order bound is proved analytically. The [root review](two_complete_polygons/root_review.md) checks these reductions and supplies an independent exact replay of all 36,400 retained pin-radius comparisons across forty-one larger orders, covering 301 residual order pairs. The output is byte-identical to the original certificate and the minimum surplus is three.

2. **An arbitrary circle and one off-circle, noncentral point.** For k distinct sites on the circle, the combined set has at least k minus an absolute constant distances, and at least k-22 for all sufficiently large k. A stated square-root deficit bound also holds at every k. The [proof](uniform_circle/pinned_circle.md) uses Kneser, Beukers–Smyth and Evertse–Schlickewei–Schmidt with all degeneration cases included. This does not imply that an arbitrary low-distance set contains a large circle.

3. **Angular samples on several circles.** The [precise inequalities](uniform_circle/several_polygons.md) bound overlaps for pairwise distinct radii and bound cross-distance incidences for two distinct centers, retaining center-site and equal-radius translation exceptions. They apply only with their stated sampling and layer hypotheses.

4. **Bounded multiplicative rank.** For every fixed rank r, every sufficiently large finite subset of a rank-at-most-r subgroup of the nonzero complex numbers has at least half its cardinality, rounded down, distinct distances. Collinear triples are allowed. The [proof](multiplicative_rank/proof.md) supplies an explicit threshold N(r), with N(r) <= 6[10 exp(24^12(2r+1))]^6. It permits arbitrarily many occupied radii, using a tuple bound and geometrically decaying layer tails. Both [independent reviews](multiplicative_rank/independent_review.md) and [the separate arithmetic audit](theory/multiplicative-rank-independent-review.md) passed. The rank of arbitrary configurations is not bounded by this theorem.

These are ordinary mathematical results with their cited primary prerequisites; none of the four full family statements has been formalized in Lean here. Novelty against every other project is not asserted merely because this run supplied a proof.

## Exact arithmetic receipts

The finite concentric-polygon prerequisite has been independently recertified using standard-library integer arithmetic, exact rational Machin bounds for pi, proved cosine remainder inequalities, directed dyadic endpoints and integer square roots. All 32,442 retained radius cases through order sixty-four and the seven equal-order extensions through seventy-one passed. The root replay matched byte for byte. See [the verifier](theory/uniform_ring_integer_check.py), [results](theory/uniform_ring_integer_check.json), and [root review](uniform_circle/root_review.md).

The new arbitrary-center residual uses the same integer primitives and exact cyclotomic identities for zero radicals and excluded radii. See [independent_integer.py](two_complete_polygons/independent_integer.py). The successful exact certificate, rather than agreement between floating-point precisions, supports the finite conclusion. Source hashes and exact output bindings are in [root_receipts.json](uniform_circle/root_receipts.json) and the independent audit manifests.

## Remaining work and publication status

**JSP-000899 / Erdos1082.erdos_1082.parts.i remains unsolved.** The original theorem quantifies over every finite real planar set with no three collinear, without a circle, polygon or rank hypothesis. No original-target checker pass, prize registration, submission PR, upstream merge or award has occurred. The worker is now testing structural consequences for a smallest counterexample, including distance-color vertex covers, prescribed-edge spanning trees and four-point Euclidean compatibility, together with possible inverse circle/rank arguments. Those active arguments are not counted as completed solutions in this checkpoint.

All completed files remain on the owned W05 research branch. No publisher-ready handoff is created. Any eventual original-target submission must use the current Justin Sun process and an authentic complete proof; it cannot reuse these partial results as a solved-target claim.
