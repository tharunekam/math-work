# Three induced diameters in the presence of an outsider edge

Let D > L > 0 be the largest two distances of a finite planar set. Suppose the diameter graph has three pairwise induced edges with disjoint endpoints, and two non-diameter endpoints have distance L. Then

    4D² < 5L².

No rarity or cardinality assumption enters this geometric inequality.

## Direction-vector proof

Normalize L to one and write x = D². Let w be the unit vector along the outsider edge and let v1,v2,v3 be direction vectors of the three diameter edges, each of squared norm x. Averaging the appropriate two cross-spoke squares gives

    |vi·w| ≤ (3-x)/2,
    |vi·vj| ≤ 2-x  for i≠j.

The first inequality uses that all spokes from either outsider to an old endpoint are at most one. The second uses that every cross pair between the selected diameter edges is at most one. The midpoint-separation terms in both averages are nonnegative. In particular 1 < x ≤ 2.

Use w as the first coordinate direction. Each second coordinate is nonzero, because (3-x)²/4 < x for 1 < x ≤ 2. Reverse each diameter vector if needed so that all three second coordinates are positive. Two vectors have first coordinates with the same weak sign.

Write those two vectors as (a,b) and (c,d), with b,d positive and ac nonnegative. The determinant terms ad and bc have the same weak sign. Therefore

    (ad-bc)² ≤ max((ad)²,(bc)²) ≤ x(3-x)²/4.

Their squared norms are x, so the planar Gram identity and the cross-diameter bound give

    (ad-bc)² = x²-(ac+bd)² ≥ x²-(2-x)² = 4(x-1).

Consequently x(3-x)² ≥ 16(x-1). If x ≥ 5/4, the bound x ≤ 2 gives (3-x)² ≤ 49/16. Combining the inequalities yields 207x ≤ 256, whereas x ≥ 5/4 gives 207x ≥ 1035/4 > 256. This contradiction proves the strict result.

## Application to twelve primary endpoints

In the hypothetical nineteen-site, nine-distance, one-rare board, there are seven outsiders to twelve primary diameter endpoints. Every outsider has at most two penultimate-distance contacts with the endpoints, by primary-two-contacts.md and its full finite-set Lean companion. Thus there are at most fourteen cross edges at distance L.

The diameter is rare, so L occurs at least twenty times. If the twelve old endpoints have at most five L-edges, at least one outsider L-edge must exist. Every one of the forty cover-six primary forests has an induced matching of at least three diameter edges. Hence the displayed bound applies whenever the old L-edge count is at most five.

For a partial rank assignment, it is sufficient that at most five old pair domains contain the penultimate rank. In that case the positive squared-gap chart may use the strict inequality 4(D²-L²) < L². It strengthens the earlier step-two chart on the eleven graphs whose largest induced matching has size three. The other graphs already have a stronger induced-matching gap bound.

## Checks and scope

The exact integer checker outsider-induced-diameter-gap-check.cjs constructs 453 eight-point examples with three induced diameter edges and the required outsider edge. Every example satisfies the strict inequality. Its parameterized circle construction also supplies 73 placements that fail the outsider spoke bound. A six-point example has squared ratio 289/225, showing why the outsider-edge hypothesis is needed.

The largest squared ratio among the accepted fixtures is 7921/6400. The checker uses arbitrary-precision integer squared distances throughout. The direction-vector proof has been independently reviewed. The scalar ThreeMatchingSpokeGap.lean companion is at 49af5ae0e555d4ac4eca7f4a3d68e607c3f404ac. It accepts unoriented vectors directly and proves the strict ratio from their norms, projections, and mutual scalar-product bounds. The physical transport is included in ThreeMatchingGeometry.lean. Its three_segments_edge_gap theorem accepts eight arbitrary Euclidean-plane points, a positive reference squared length s, three equal segment squared lengths d, and the six groups of four bounded cross distances. It concludes 4d < 5s. The frame coordinates are the scalar product and determinant with the reference-edge vector, each divided by s. This obtains normalized directions without a square root or an orthogonal-coordinate choice. Native compilation remains pending.
