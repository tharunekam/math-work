# Aggregate interior refill density and contact-length penalty

2026-12-14 UTC, w57 generation 5 supporting note; written mathematics only. Inherit the hypotheses and notation of CANONICAL-SKELETON-CONVEX-POCKETS.md (commit 8d2db383f8aa14e1e7e5c1358b1b68d331a94e49).

For any convex polygon F of area a and perimeter p, the area of its strict 1-erosion E is at least max(0,a-p). For proof, the removed strip consists of points within distance 1 of the boundary. At a closest boundary point an interior point of F has a perpendicular foot on an edge (if the nearest point were a vertex, at least one incident edge would admit a closer point because the vertex angle is strictly below pi). The strip is therefore covered, up to null sets, by the inward rectangles of width 1 on the edges. Their total area is p.

Let e be the number of original unit edges in S, P the perimeter of H=conv(S), C the summed lengths of the added hull bases, and m_H the number of original labels in H outside S, including those on added bases. All bounded faces of the augmented graph W are convex by the preceding note. Their areas sum to area(H), and their perimeters sum to 2e+2C-P, because every nonboundary edge is counted twice and every hull edge once. This is at most 2e+P since C<=P.

Apply the simultaneous refill inequality to all cells, dropping positive parts and using ceil(x)>=x. With tau the minimum vertex cover of the full original diameter graph,
    m_H >= (2/sqrt(3)) [area(H)-2e-2C+P] - tau + 1
        >= (2/sqrt(3)) [area(H)-2e-P] - tau + 1.
The same derivation restricted to pockets gives, with a_pocket their combined area, and b the original outer face walk length,
    m_pocket >= (2/sqrt(3)) [a_pocket - (b-P+2C)] - tau + 1.
Indeed their summed perimeters are sum(L_i+c_i)=b-P+2C.

Together with the upper pocket capacity these yield the necessary inequality
    (2/sqrt(3)) [a_pocket - (b-P+2C)] - tau + 1
      <= M sqrt(2 b (b-P)),
where M is the longest occupied unit chain, interpreted as 0 when none is occupied. The lower bound can be negative, and does not force a contradiction absent new perimeter/area control.

Normalization detail for the exact catalog HasMinDist1 formulation: if the refill/deletion competitor with n sites has minimum pair distance strictly above 1, rescale by the reciprocal of that distance. Its diameter decreases further and it becomes an exact minimum-distance-one packing. Thus the contradiction applies to that formulation as well.

All estimates concern original mobile labels. The trial lattice packings are only competitors. No new Lean claim or solution of the root is made.
