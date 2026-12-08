# Outside sites without an old spoke for two rotated equilateral triangles

Suppose six points are the vertices of two distinct equilateral triangles inscribed in the same circle and are not a regular hexagon. Suppose the whole planar set determines at most eight positive distances. At most six noncentral additional points have no spoke of an original length to the six pins. Consequently an order-17 example with no seventh point on the host circle must have at least four noncentral external observers with an original spoke.

Normalize the circle to radius one. Each triangle contributes its side square 3. The squared cross lengths are the three projections of a rotated equilateral triangle, translated and scaled. These three are distinct unless the two triangles coincide or form the regular hexagon. None equals 3, since a unit-circle chord with square 3 subtends 120 degrees and joins two points of the same equilateral triangle. Thus exactly four original squared lengths occur.

For any observer P at radius r its three squared spokes to either triangle have sum 3(1+r²), and their three squared pairwise differences sum to 18r². This follows from the three triangular-coordinate polynomials in EquilateralSpokes.lean. The two triples have equal sum and sum of squares. If they share any entry, their residual pairs have equal sum and product and hence the two multisets coincide.

A noncentral P can have a repeated spoke within a triangle only along one of its three symmetry axes. The two triangles' axis systems meet only at the center, since equality of an axis would imply a rotation through a multiple of 60 degrees and force coincidence or the regular hexagon. Therefore if the triples were disjoint, at least five distinct spokes would occur. A P with no old spoke has only four possible fresh values, so the triples coincide. They consist of three distinct labels. On the unit circle the two points with a given projection are reflections in the axis OP. Since the triangles are disjoint, reflection in OP exchanges them. There are three such unoriented axes, permuted by 120-degree rotations.

For each realized triple (x,y,z), the symmetric relation
[
(x-y)^2+(x-z)^2+(y-z)^2-6(x+y+z-3)=0
]
holds. If two valid triples are (x,y,z) and (x,y,w) with distinct z,w, subtracting gives z+w=x+y+3. No three distinct 3-subsets of four labels can satisfy the relation, since they could be named abc,abd,acd and the two relations would give b=c. Thus at most two fresh triples occur across the entire configuration.

A fixed triple fixes r by its sum. It occupies at most three positions related by rotation through 120 degrees: the two signs on a single axis cannot give the same projection multiset. Indeed this would make three projections symmetric about zero, so one of the vertices would be perpendicular to the axis. Reflection would place its antipode in the second triangle and the six pins would form a regular hexagon. There are at most 2·3=6 uncalibrated noncentral sites, as asserted.

The no-three-triples and equal-residual-pair identities have Lean sources in 4334e302adce4d1df4613f0c704813c78aed4204; full geometric result is an ordinary proof. Calibrated observers in this varying family still require treatment.