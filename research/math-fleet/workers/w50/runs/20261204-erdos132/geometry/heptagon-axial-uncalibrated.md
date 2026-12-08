# Six regular heptagon pins with uncalibrated extra sites

Let A contain six vertices of a regular heptagon. Call its three squared chord lengths old. Suppose A realizes at most eight distances, and that no off-circle, noncentral site has an old distance to one of the six given vertices. Then |A|≤15. In particular this eliminates the corresponding branch at n=17. The assumption on old spokes is vacuous for any other point on the same circle except the missing heptagon vertex: a chord of the old length from a polygon vertex ends at another polygon vertex.

Scale the circumradius to one and put the missing vertex at 1. The six given pins are ζʲ for 1≤j≤6, with ζ=exp(2πi/7). Let T=ζ+ζ⁻¹, so T³+T²−2T−1=0. The possible double projections onto a heptagon radius are

    C = {2, T, T²−2, 1−T−T²}.

The three old squared distances are 2−c for c∈C outside 2. An extra noncentral point other than the missing vertex has only fresh spokes to the six anchors. There are at most five fresh levels. Two of its six spokes therefore agree, placing it on a perpendicular bisector of a chord, hence on one of the seven axes through the center and a polygon vertex. Write such a point as rζʲ with signed r≠0. The representation is unique because the heptagon has odd order. Allow the center and the missing polygon vertex separately.

For j≠0 the spoke spectrum S₄(r) consists of all 1+r²−cr with c∈C. Indeed dropping vertex zero from a full heptagon loses at most one of a reflected pair of anchors, and the single projection 2 still comes from vertex j itself. For j=0 the spectrum S₃(r) omits only c=2. At fixed r each of these three or four values is distinct.

If no new site lies outside the missing-vertex axis, all extras belong to a line. At most nine distinct collinear points can use eight distances, by looking at the distances from the leftmost one; the six original vertices are off this line. If all the new noncentral sites other than the missing vertex have a single signed radius, there are at most seven of them. Both cases give |A|≤15, allowing the center and the missing vertex.

Otherwise choose a non-missing-axis new site of radius r with four fresh spokes. Every distinct new radius s shares at least two spoke values with r, because even S₃(s) contains three of the at most five fresh levels. If some site with radius s is also outside the missing axis then at least three spokes agree. In two distinct agreements choose distinct c,e∈C for r and distinct d,f∈C for s. Subtract the agreements to obtain

    λ = s/r = (c−e)/(d−f),
    r(1−λ²) = c−λd.

Here λ=1 is excluded by s≠r. If λ=−1, an agreement would require c=−d; no two C elements are opposites, as checked in its exact cubic power basis. Hence r and s are given explicitly for all 144 assignments of ordered distinct projection pairs. All computations from this point take place in Q(T). No field assumption was made on the original sites.

Discard zero radii and old-spoke cases. Each candidate s must have at least two actual agreements with S₄(r) when it is used on the missing axis and at least three on any other axis. The 144 assignments produce 24 possible r that admit a different s. No s passes the stronger full-axis check. Of the 24, twenty-one allow one s on the missing axis, and three allow three s there. The latter three r are −T, 2−T² and T²+T−1.

For each r form a superset consisting of the six original pins, all seven rζʲ, the marked extra radii s on the missing axis, the center and the missing heptagon vertex. These supersets have size 16 or 18. Enumerate every subset containing all six pins, allowing any selection of the extras. The pairwise squared distances are r²+s²−rs(ζʰ+ζ⁻ʰ) with h the index difference reduced up to sign. Equality is coefficientwise equality of reduced rational triples in the cubic field. The largest subset with at most eight distances in any of the 24 finite frames has only 10 sites. In particular there are 39 subsets of size ≥17 to check across the three exceptional frames. In each frame their distance-count histogram is 21:1, 22:2, 25:1, 26:2 and 28:7. The smallest is already far above eight.

Replay with `node heptagon-axial-uncalibrated.mjs`. The adjacent JSON records its exact V8 execution, and lists all 24 signed radii and all associated secondary radii. This supplies an ordinary finite proof for the uncalibrated heptagon branch. It does not require the one-rare assumption. The calibrated seed branches and native formalization are separate.
