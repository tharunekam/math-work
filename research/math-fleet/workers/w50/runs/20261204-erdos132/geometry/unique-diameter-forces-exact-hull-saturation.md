# A unique diameter forces exact equality on the outer hull

Let the finite noncollinear planar configuration A have n≥5 sites and h extreme convex-hull vertices H, and suppose exactly one pair AB has the maximum length D. Let d be the second-largest length and t its multiplicity within H. If d occurs more than n times, then:

- it occurs exactly n+1 times;
- t=h+1, reaching the sharp convex bound when the diameter is unique;
- every noncorner is at distance d from exactly one of A and B. In particular there are no uncovered sites.

Indeed each noncorner with a d neighbor has that neighbor in {A,B}: moving the noncorner to an extreme vertex strictly increases the distance to the neighbor, and the larger pair must be AB. All sites except A and B lie in the closed lens of the two d-disks about A and B. If an intersection point of their boundary circles occurs in A, it is an extreme vertex of the entire set. In coordinates parallel to AB the two intersection points are the unique highest and lowest points of the lens, while A and B have zero signed perpendicular coordinate. In the tangency case D=2d the lens is a singleton, and distinctness excludes n≥5. Thus every noncorner has at most one d neighbor. There are at most n−h noncorner d incidences, with no double counting. Consequently t≥h+1 and in particular t is the second-largest multiplicity by length on H. Vesztergombi's convex-polygon bound gives t≤h+m₁(H)=h+1. Equality throughout yields all assertions.

In particular a unique-diameter configuration whose extreme polygon has at most h pairs at any fixed subdiameter length has two rare lengths. On any nonrectangular, nonrhombic parallelogram the shorter diagonal contributes at most once to one of two side lengths, each repeated twice. The maximum diagonal is unique, so its four corners have at most three equal subdiameter lengths and d is rare.

Source: [K. Vesztergombi, On the distribution of distances in finite sets in the plane, Discrete Math. 57 (1985)](https://doi.org/10.1016/0012-365X(85)90162-1). The lens observation is an ordinary geometric reduction; it requires no arithmetic hypothesis or radius-gap assumption.
