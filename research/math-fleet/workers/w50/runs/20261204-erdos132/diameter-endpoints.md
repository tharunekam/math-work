# Diameter endpoints and rare distances

Let A be a finite planar configuration of n points of positive diameter D. Let B consist of endpoints of pairs of length D. A hull pin means a point x of A that admits a supporting line of its convex hull, including points on a side. Let R be the number of realized distances with at most n unordered pairs.

## A subdiameter circle meets at most two diameter endpoints from a hull pin

Fix a hull pin x and 0<r<D. Put x at the origin and place the supporting line horizontally with all sites in the upper half-plane. If three sites a,b,c of B were at distance r, their arguments can be taken in [0,π] in strictly increasing order. Choose z with |zb|=D. The strict inequality r<D gives z≠x. Its argument φ also belongs to [0,π]. The middle of three distinct real numbers is strictly closer to φ than at least one endpoint. All angular differences are at most π, so the cosine rule gives |zb|<max(|za|,|zc|)≤D, a contradiction.

Each y∈B is an exposed hull vertex: the tangent at y to the diameter-D disk centered at any diameter partner has y as its sole contact with the disk. Thus every subdiameter length in B has degree at most 2 per vertex, and at most |B| unordered pairs. The diameter count in B is at most |B| by the Hopf–Pannwitz theorem. If A=B, every realized length in A is rare. In particular R≥ceil((n−1)/2), by pair counting. This includes noncyclic polygons equipped with a perfect diameter matching.

## Saturated core distances on the boundary of an intersection of balls

Write m=|B| and K=⋂_{b∈B} closedBall(b,D). Every b∈B lies on ∂K. The set K is a compact strictly convex body with nonempty interior. Indeed, if u,v∈B are diametrical and o is their midpoint, |b−o|²≤3D²/4 follows from the parallelogram identity for every b∈B. Any open chord in the intersection of the finite family of strictly convex disks is interior to all disks. Every boundary point y of K activates at least one defining disk, that is, |yb|=D for some b∈B.

For x∈∂K, all of K lies in a supporting half-plane through x. The preceding angular obstruction applies to any three boundary points at equal distance r<D from x: take the disk center which is active at the middle point. Hence x has at most two r-neighbors on ∂K. There are exactly two: a boundary arc in either direction from x to a point at distance at least D must cross level r. In particular the shorter-distance neighborhood of x is the open arc between its two r-neighbors that contains x.

For completeness, parametrize ∂K by counterclockwise arclength in ℝ/ℤ. Let g_r(x) be the first r-neighbor forward from x and h_r(x) the second. They vary continuously with x and r for 0<r<D: points immediately before and after either one have distances strictly on opposite sides of r, because there are exactly two level points and the open arcs between them contain x and a point at distance at least D. Apply the intermediate value theorem to two small disjoint arcs and pass to limits. For every x and r, exactly one of g_r(g_r(x)) and h_r(g_r(x)) equals x. This branch choice is locally constant by continuity and disjointness of the branches. For small r it must be the second: the two forward arclength increments tend uniformly to zero and remain positive. To see uniformity, use uniform continuity of the inverse boundary parametrization and a fixed short forward arclength δ. The minimum over x of |x−(x+δ)| is positive, so the first crossing lies inside arclength δ for small enough r. Connectedness of ∂K×(0,D) proves h_r∘g_r=id everywhere. The backward version likewise gives g_r∘h_r=id. Thus g_r is a homeomorphism, preserving cyclic order because its lift x↦x+the positive forward increment has degree 1.

For d<D, suppose there are m pairs of B at distance d. Every vertex then has its full two partners. Therefore g_d permutes B in cyclic order, giving some constant step k with 1≤k<m/2. The strict upper inequality follows because the first forward partner is earlier than the backward partner, of step m−k. Conversely, at most one full distance corresponds to a given step.

## A single exceptional convex site

Assume A is strictly convex, A=B∪{z}, z∉B. If a distance is frequent it is smaller than D. Its core multiplicity is at most m and the number of pairs to z is at most 2 by the hull-pin lemma. To exceed n=m+1, both bounds must be attained. Each frequent distance therefore gives a distinct complete cyclic step on B.

**Reflection lemma.** For a strictly convex m-gon P_0,…,P_{m−1} in cyclic order, call k a complete step if |P_i P_{i+k}| is independent of i. Five consecutive complete steps k,…,k+4 with k+4<m/2 force the vertices to be cocircular. Write τ_i for reflection in the perpendicular bisector of P_iP_{i+1}. Whenever j,j+1 are complete, the distances from P_{i+j+1} to the endpoints of this side are the same as the distances from P_{i−j} in reverse order. Both points are strictly on the inner side of the side line. Their positions with these two distances and a choice of side are unique. Hence τ_i(P_{i+j+1})=P_{i−j}. For j=k,…,k+3 these equalities give four cyclically consecutive reflected pairs.

Writing s_i=|P_iP_{i+1}|, comparing successive reflected pairs gives s_{i+k+1}=s_{i−k−1} and s_{i+k+2}=s_{i−k−2}. Thus 2k+2 and 2k+4 are periods, and s_i has period 2. The unsigned exterior turning angles at the two interior points of the four-site chain are invariant under reflection and reversal. They consequently have periods 2k+3 and 2k+5. These have greatest common divisor 1, so all turning angles coincide. The reflection across the perpendicular bisector of each edge now maps the whole polygon onto itself: start with this edge reversed and extend in both directions using the common exterior angle and the 2-periodic side lengths. These symmetries exchange each pair of consecutive vertices. They fix the arithmetic centroid and act transitively on the vertices, so the vertices are equidistant from the centroid.

If B is noncyclic, among the L=⌊(m−1)/2⌋ possible steps, each disjoint block of five contains at least one incomplete step. The number of frequent distances is at most L−⌊L/5⌋. Altman's convex distinct-distance bound gives at least ⌊(m+1)/2⌋=L+1 realized lengths. We obtain
`R ≥ 1+⌊L/5⌋ = 1+⌊(m−1)/10⌋`.
If B is cyclic, the companion large-circle result applies with one outlier and yields R≥(m−2)/4−O(m^(2/3)). In particular the two cases give a linear lower bound for sufficiently large strictly convex configurations with precisely one site incident to no diameter. The near-circle result is an independent dependency for the cyclic case.

## Relation to the literature

Clemen, Dumitrescu and Liu use Altman's distinct-distance bound and Fishburn's classification of the equality cases to obtain two rare distances for convex configurations, without requiring diameter incidence. Their result does not assert asymptotic growth. The ordinary arguments above address the restricted diameter-endpoint configurations. They do not establish an unrestricted convex lower bound that grows with n.

- F. Clemen, A. Dumitrescu and D. Liu, *On multiplicities of interpoint distances*, section 2.1, https://arxiv.org/abs/2505.04283.
- P. Fishburn, *Convex polygons with few intervertex distances*, Computational Geometry 5 (1995), 65–93, https://doi.org/10.1016/0925-7721(94)00020-V.
