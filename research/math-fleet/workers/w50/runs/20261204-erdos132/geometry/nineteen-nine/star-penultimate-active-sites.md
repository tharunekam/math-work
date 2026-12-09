# A diameter star and the second-largest distance

The arbitrary-ratio theorem for three or more leaves was already in ../diameter-gap-star/all-ratios-three-leaf-star.md. The argument here gives the same worst-case bound together with an expression depending on both the diameter and penultimate spoke counts.

Let A be a finite planar set with n sites, with largest and second-largest distinct distances D>L. Suppose every diameter is incident to a site o, and let b be any diameter neighbor of o. Then the number of unordered L-pairs is at most n+1. **If o has at least three diameter neighbors, L occurs at most n times.** In this case D and L are both rare, for every diameter ratio.

For the geometric step, place o at the origin with b on the positive vertical axis. Every other site z is in the open upper half-plane. Indeed, for z other than b,o the inequality |z-b|≤L<D gives 2z·b≥|z|²+D²−L²>0. The direction of b itself also lies in this half-plane. On either positive-radius semicircle centered at o, take three sites in order. The middle site is strictly closer to any y in the same open half-plane than at least one of the two outer sites. To verify this, write the middle horizontal coordinate as a strict convex combination of the outer coordinates. Its positive vertical coordinate exceeds the same convex combination of the outer vertical coordinates, by strict concavity of the semicircle. Taking the scalar product with y gives a value strictly above the corresponding weighted average. All three sites have the same norm, so the squared distance to the middle site is strictly below that weighted average of the two outer squared distances. This is also the previously kernel-checked lemma Erdos132.DiameterArc.middle_not_farthest in the seven-point proof.

Remove o and write B=A minus {o}. All distances in B are at most L. If k sites of B are at distance L from o, at least max(k−2,0) of these sites are strictly between the angular endpoints on that semicircle. They have no L-neighbor in B by the geometric step. Among the remaining sites the L edges, when present, form a planar diameter graph. Their number is at most the number of active sites by Hopf–Pannwitz. Adding the k edges at o gives at most n−1−max(k−2,0)+k≤n+1. When k≤1 the bound improves immediately to n.

If there are at least three diameter neighbors of o, at least one of them is strictly between the two angular extremes on the D-circle. The same argument shows that it has no L-neighbor in B. It is distinct from every L-spoke endpoint. This gives one further inactive site and the bound n. More generally, with d diameter neighbors the same calculation gives

    e_L(A) ≤ n − 1 + k − max(k−2,0) − max(d−2,0).

The bound uses no restriction on L/D. Together with the golden-ratio classification, a counterexample above the golden ratio with a star diameter graph must have exactly one or two diameters.
