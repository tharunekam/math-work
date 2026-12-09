# Linear outer-walk direction defects without lattice phase coherence

2026-12-08 UTC, w57 generation 2. Written mathematics only, not Lean-verified or independently reviewed. Strengthens the bounded-direction component obstruction in DIRECTION-DEFECT-COMPONENTS.md in a different setting: one minimum hereditary local core at the original coordinates, counting boundary contact incidences and permitting approximate directions. Uses the outer-walk bound of RHOMBIC-AREA-EXCHANGE.md, whose pinned sparsity input is written, not a native receipt. The independent geometric inequality below requires no optimizer hypothesis.

## 1. General geometric inequality

Let H be a finite planar one-separated set of diameter D>1 with a connected plane unit-contact graph G (a connected subgraph suffices). Let T be any nonempty subset of the diameter endpoints internal to H, t=|T|. Write b for the length of the exterior facial walk of G, counting each occurrence of an edge, including both incidences of an exterior bridge. Choose r>=1 unit vectors u_1,...,u_r; these may depend on H. For 0<=epsilon<=1/2 call an exterior edge incidence bad if its unoriented unit direction has Euclidean distance greater than epsilon from every +/-u_j (either orientation gives the same test). Let B be the number of bad incidences. For every positive integer L with L epsilon<=1/2,

    t <= B + b/(L+1) + 2 + (2L+1)^r (3+4 D L epsilon).       (1)

In particular this does not require any common lattice, phase, contact-label consistency, additive independence or approximation to a global displacement group.

### Ordering the exterior walk

Every p in T with diameter partner q is uniquely exposed by v_p=p-q, because expanding |x-q|^2<=D^2 gives

    v_p dot (x-p) <= -|x-p|^2/2 < 0   for x != p.

It is therefore a strict convex hull vertex, occurs on the exterior facial walk, and v_p has norm D. Choose one occurrence of each p on that walk corresponding to its outward support direction v_p. The chosen occurrences are in cyclic hull order, with the orientation of the walk chosen counterclockwise. Here is a justification valid for cut vertices and bridges. Take a sufficiently small closed regular neighborhood of the finite embedded graph: small disks at vertices joined by thin strips along edges, so nonincident pieces are disjoint and attachment sectors at each vertex are disjoint. The exterior boundary is a simple closed curve tracing the exterior facial walk; each exposed vertex has an arc on it in its outward direction. One may equivalently use a sufficiently small constant-distance offset of the graph, with disks of the same radius as the half-width of its edge capsules. Away from incident vertices choose the radius smaller than all positive separations; near each vertex the outward circular sector and successive incident-edge strips trace the facial sectors. In particular p+delta*v_p/D is the unique maximizer of v_p on the offset, since p is the unique maximizer on G and the offset is G plus the closed delta-disk. All such marked boundary points are strictly exposed hull points of the offset, in the same cyclic order as their exposing normals. Their cyclic order along its outer Jordan curve must agree up to reversal with their convex-hull order: a different cyclic order gives two disjoint subarcs joining alternating convex-hull vertices, contrary to disk separation (use the convex hull of the offset, perturbing the arcs inward except at endpoints if necessary). The exterior boundary of the small neighborhood follows the walk with the prescribed occurrences, including traversals on both sides of each bridge. This gives the asserted order. For t<=2 the two cyclic orders coincide; collinear H has at most two terminals and (1) is immediate.

Cut the exterior walk at the chosen t occurrences. The t cyclic subwalks have positive integer lengths ell_i with sum b. Each joins consecutive marked terminals p_i,p_{i+1} in hull order. If an interval includes a bad edge incidence, charge it to one such incidence in its own subwalk. There are at most B such intervals. The number with ell_i>L is at most b/(L+1). These two discarded families need not be disjoint.

### Disjoint tangent-angle intervals

For distinct chosen terminals p,s with vectors v=p-q,w=s-z as above, both crossed distances are <=D, so their midpoint difference a=(p+q-s-z)/2 satisfies

    |a|^2 + |(v+w)/2|^2 <= D^2,
    |a| <= |v-w|/2,
    |p-s| <= |v-w|.

Thus chosen vectors are one-separated, have distinct directions, and any positively oriented arc of length a_0 on the radius-D circle contains at most a_0+1 of them (order the points; each intervening arc has length at least the chord, hence >=1). They are in cyclic order of the exposed hull vertices. Let phi_i be the direction of v_{p_i} and alpha_i the positive angular gap to v_{p_{i+1}}, with the seam unwrapped. The alpha_i sum to 2*pi, so at most two gaps have alpha_i>=pi; discard them. For each remaining interval put d_i=p_{i+1}-p_i. The two exposing inequalities give v_{p_i} dot d_i<0 and v_{p_{i+1}} dot d_i>0. For 0<alpha_i<pi these two half-plane inequalities place arg d_i strictly inside

    I_i=(phi_i+pi/2,phi_i+pi/2+alpha_i) mod 2*pi.

These open intervals have disjoint interiors over all i.

### Finite approximate displacement alphabet

For an interval not yet discarded, every directed edge of its subwalk is within epsilon of a signed u_j, and its length is <=L. By summing the errors we obtain

    |d_i-z_i| <= L epsilon,   z_i=sum_j c_{ij} u_j,   c_{ij} in Z, |c_{ij}|<=L.

At most (2L+1)^r different z_i can occur. Since |d_i|>=1 and L epsilon<=1/2, z_i!=0 and d_i dot z_i>0. The sine of the angle between d_i and z_i is at most |d_i-z_i|/|d_i|<=L epsilon (take the cross product with z_i). Hence the angular distance is <=2L epsilon. For a fixed possible z, every surviving interval using z intersects the closed arc of half-width 2L epsilon about arg z. There are at most two such intervals whose starting tangent lies outside that arc: their interiors would have to enter it across an endpoint and the interiors are disjoint. (For a singleton arc there is at most one interval containing the point.) The number of starts inside is at most 1+4 D L epsilon by the one-separated chosen-vector count, which is unchanged by the common pi/2 rotation. Thus at most 3+4 D L epsilon intervals use any fixed z. Sum over the finite alphabet and add the discard counts. This proves (1).

## 2. Actual original hereditary optimizer consequence

Let A be a triangle-free original global optimizer and H a minimum hereditary local diameter core, as in MINIMAL-CORE-PARALLEL-CUTS.md. Here T is ALL internal diameter endpoints of H, not the entire terminal set of A. The written pinned-sparsity plus Euler argument of RHOMBIC-AREA-EXCHANGE.md gives b<=4t-6; the two portions of the exterior walk between a diameter pair each have length >=D, hence b>=2D. In particular

    t >= D/2 + 3/2.

This derives the needed linear terminal lower bound directly for H; it does NOT invoke the native original-global chord theorem with H incorrectly substituted for A. Also t<=4D by the hull perimeter bound.

For any fixed r, any sequence of such original optimizers of unbounded D, any varying choices of r directions and any epsilon=o(1), (1) gives

    liminf B/t >= 1,   liminf B/D >= 1/2.                    (2)

Indeed divide by t, keep any fixed L, use b/t<=4, D/t<=2, and let D tend to infinity. The finite alphabet term divided by t tends to zero. This yields liminf B/t>=1-4/(L+1). Then let L tend to infinity. Every unoriented edge appears at most twice on the exterior walk, so at least (1/4-o(1))D DISTINCT original unit edges of the hereditary core have directions outside the given approximate alphabet. The conclusion applies even if the rest of the core uses only these directions. No upper bound on the number of edges away from the exterior walk was used.

For exact direction membership (epsilon=0), choosing L=floor(t^(1/(r+1))) gives the uniform rate B>=t-O_r(t^(r/(r+1))). For slowly growing r or nonvanishing tolerance, the finite estimate (1) is available directly rather than an unsupported asymptotic assertion. In particular if r is fixed and only o(D) boundary incidences lie outside vanishing neighborhoods of these directions, no such sequence of triangle-free optimizers exists.

## 3. Scope

This is a boundary direction obstruction, not an exact-triangle theorem. It is stronger than requiring the number of exceptional contact edges anywhere in the core to tend to infinity: under the stated hereditary-core input they must occur linearly often on the exterior walk, even when a bounded direction alphabet is only approximate and varies with the optimizer. It avoids the need to align lattice phases between distinct patches or to round their terminal endpoints. The proof also shows a way to combine interior grid approximation with a boundary argument: it would suffice to transfer a bounded approximate alphabet of unit directions to all but o(D) exterior incidences, without proving bounded connected grain count. The interior angular-excess estimates so far allow O(D) defective incidences and do not give that transfer. The original disjoint nonunit matching remains unexcluded. No new optimizer, exact triangle in A, Lean build, independent review or upstream submission is claimed.
