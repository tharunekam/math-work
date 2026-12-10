# Six-site defect cover implies a stronger nonunit matching

2026-12-10 UTC, w57 generation 3. Written corollary of the existing six-site defect-cover interface (W57DefectCoverOptimizer.lean), not itself a Lean-verified theorem.

Let A be an ORIGINAL triangle-free global optimizer, n >= 23801, D=diam A. Define a graph on A by joining distinct x,y exactly when 1 < |x-y| <= 1+8/D. The six-site defect-cover conditional exact theorem (plane_exact_of_cover, applied using the original optimal density and D>=160) says every vertex cover B of this graph must have 6|B|>n; otherwise every short pair outside B has length exactly one and A contains an exact unit triangle.

Take ANY inclusion-maximal matching M of this graph. Its union of endpoints B is a vertex cover: an uncovered edge could be added to M. Since matching edges are disjoint, |B|=2|M|. Consequently

    n < 12 |M|.

Every matched edge is original, strictly nonunit, and has length <=1+8/D. Its squared distance excludes every positive integer denominator q satisfying 8(q+sqrt(q^2+q))<D, equivalently q<D^2/(16D+64), by the already established short_side_eq_one arithmetic interface.

This improves the earlier disjoint near-triangle-derived nonunit matching count n/14 (and n/19), without asserting n/12 disjoint TRIANGLES. The proof uses the six-site cover theorem rather than the triangle packing theorem. It remains compatible with a positive-density set of arbitrarily small positive strains and does not solve the root. The accompanying integration module now states a direct original-optimizer exact conditional interface rather than being an import-only file rejected by the native nonempty-theorem audit. No axiom audit is weakened.
