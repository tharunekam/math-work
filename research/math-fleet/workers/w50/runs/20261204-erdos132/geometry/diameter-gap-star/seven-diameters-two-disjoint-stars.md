# Equality with seven diameters in two disjoint stars

Assume the diameter graph is exactly two vertex-disjoint stars with seven total edges (and possibly isolated sites). If the second distance is frequent, the following conditions are forced for every n. Scale that distance to one. The two hubs a,c have distance one and a unique common unit neighbor x; the triangle acx is equilateral. All three globally unit-inactive sites are interior leaves on the two diameter arcs. No ordinary sites are unit-neighbors of each other. Exactly four unit edges occur among all diameter endpoints. The two nontrivial hub-leaf extreme pairs form two isosceles trapezoids sharing ac. All six effective endpoint disks must contribute to the complete ordinary boundary-incidence excess described below. These conditions concern the unsettled seven-edge case below the thresholds of the [earlier public note](https://github.com/plasma-ai/erdos/blob/5c555a89c6305fa110d3280c5e3561bfaff946da/wiki/research/erdos_132/two_cover_diameter.md).

## Saturation

Write D>1 for the diameter and C=A∖{a,c}. In the terminology of the public theorem, its overlap and inter-hub diameter indicators are both zero. Its lower bound on unit-inactive sites gives z≥7−4=3. Its upper bound m(1)≤n+2+h+ε−z, with h≤1 for common unit neighbors and ε≤1 for ac being unit, forces equality: m(1)=n+1, h=ε=1 and z=3. Each star has at least two leaves, otherwise the other star has six leaves of which four are inactive. Thus all three inactive sites are the intermediate diameter leaves, and the four extreme diameter leaves are active. Every ordinary site is unit-active.

The same equality proof says that among the union of the two hubs' unit-neighbor sets in C, precisely four distinct sites have an internal C-unit neighbor. Each hub contributes its two distinct angular extremes; every strict middle member has no C-unit neighbor by the short-arc lemma. The four surviving sites must be distinct. Thus x, the common unit neighbor, is interior in *both* ordered unit-neighbor arcs, and its only unit neighbors in A are a,c. It is ordinary.

Every ordinary site is in the intersection of the three unit disks about a,c,x, an equilateral Reuleaux triangle. A pair at distance one inside this body must consist of a corner and a point on its opposite circular arc (including its other corners). Indeed the endpoints are on the boundary, and at a smooth circular arc point the unique support normal is its radius line; a unit chord along that normal goes directly to the arc center. A pair of corners is already included in the statement. Since a and c are not ordinary and x has no internal C-unit mate, no two ordinary sites are at distance one.

## The four effective leaves

Place a=0,c=1 and x=exp(iπ/3), regarding the plane as complex. Set λ=arccos(D/2). Each leaf b of a has the form D exp(iθ) for

    π/3−λ ≤ θ ≤ λ < π/3,

because b is within one of both c and x. Each leaf d of c has the reflected form 1−D exp(−iφ), with φ in the same interval. These intervals have positive length because both stars have at least two leaves. At a the ordinary common neighbor x has angle π/3; a unit neighbor strictly beyond that angle is farther than one from c, so must be a diameter leaf of c. It is the unique high-φ leaf u at φ=λ, using the two distances to a,c and the upper-half-plane condition. Similarly a has its high-θ leaf v at θ=λ with |v−c|=1. No other a/c-to-leaf unit edges can occur: the two hull pins already have two diameter-active unit neighbors each, including one another. The points a,c,u,v form an isosceles trapezoid symmetric in the perpendicular bisector of ac.

Two leaves of the same star have mutual distance at most

    2D sin(λ−π/6) = √3 D sqrt(1−D²/4) − D²/2 < 1.

The strict inequality follows by squaring the positive comparison, since (1+D²/2)²−3D²(1−D²/4)=(D²−1)²>0.

For any fixed c-leaf d, write its polar angle about a as β, with 0<β≤π. Its radius s=|d−a| satisfies 0<s≤1. The cosine rule at a gives cosβ=(1+s²−D²)/(2s)≤1−D²/2<D/2, since the left expression increases with s>0. Thus β>λ; its distance to an a-leaf at angle θ decreases strictly as θ increases on the displayed interval. The reflected argument makes each c-leaf distance to a fixed a-leaf strictly decreasing with φ. Because all leaf-to-leaf pairs lie in the diameter-at-most-one set C, the sole possible leaf-to-leaf unit contact is the pair b₀,d₀ at the least θ and φ.

## All possible boundary incidence is used

There are nine diameter endpoints. Six of these are unit-active: the hubs and the two extremes in each family. Let K be the intersection of the unit disks about those six active endpoints. Each of the n−9 ordinary sites lies in K and has at least one boundary contact (there are no ordinary–ordinary unit edges). Write J=Σ_o(deg(o)−1) over the ordinary sites. The [equal-disk boundary estimate](disk-boundary-diameter-cover.md) gives J≤6. There are at most four unit edges among the six active diameter endpoints: ac, au, cv and the possible b₀d₀. Thus n+1=m(1)≤n−9+6+4=n+1, so all bounds are tight. In particular |b₀−d₀|=1 and J=6.

The quadrilateral a,c,b₀,d₀ has equal diagonals |a−b₀|=|c−d₀|=D and equal opposite sides |a−c|=|b₀−d₀|=1. Its side cb₀ is different from its diagonal and the two other vertices are on the same side of its line, by strict convexity of all diameter endpoints and crossing of the diameters. Reflecting across that side's perpendicular bisector swaps c,b₀ and a,d₀ by their two distances and the common choice of half-plane. It is therefore an isosceles trapezoid and is cyclic. In angular coordinates the remaining constraint is

    D cos((θ₀+φ₀)/2)=cos((θ₀−φ₀)/2),
    tan(θ₀/2)tan(φ₀/2)=(D−1)/(D+1).

If all six active disks have genuine boundary arcs, all six switches between them must be occupied ordinary sites. If a disk touches K in only one point it can contribute there, and no six-distinct-junction assumption is made. The constraint J=6 still requires every positive arc switch and every singleton contribution. These are exact structural restrictions, not a proof excluding the final two-parameter family or a full solution of the finite seven-edge case.
