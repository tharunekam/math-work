# Mesoscopic original triangular phase charts from the Delaunay strain budget

2026-12-10 UTC, w57 generation 3. Written mathematics; not Lean-verified or independently reviewed. This is a local, approximate phase theorem for original sites, not a proof of an exact unit triangle.

## Statement

Use ORIGINAL-DELAUNAY-STRAIN-BUDGET.md's notation. A is an original one-separated n-point global diameter minimizer, D >= 160, K=conv(A), E is the sum of good face area excesses, B and L are the counts of bad-radius and good-long faces. Let V be the set of vertices incident to any bad or long face, so |V| <= 3(B+L). Fix r >= 4 and 0 < tau <= 1/100.

Except for at most

    24 r D + 36 r^2 + 36 r^2 |V| + 1800 r^2 E / tau

original centers p, there is a triangular unit lattice phase Lambda_p through p and a continuous piecewise affine map F on the open disk U=B(p,2r) satisfying

    F(p)=p,
    |F(x)-F(y)-(x-y)| <= 24 tau |x-y|       (x,y in U).

Every original site in B(p,r) maps to Lambda_p, and every point of Lambda_p in B(p,r) is the image of a unique original site in B(p,3r/2). On these sites the displacement is respectively at most 24 tau r and 36 tau r.

In particular for a minimum diameter cover c=O(D), take r=D^(1/4) and tau=D^(-3/8), for all sufficiently large D. Since |V| and E are O(D), n >= pi D^2/(2 sqrt(3)), the excluded population is O(D^(15/8))=o(n), and the displacement error is O(D^(-1/8))=o(1). This supplies complete mesoscopic near-lattice charts for a 1-o(1) proportion of ORIGINAL vertices; charts are allowed distinct phases.

## 1. Selecting a low-strain disk

For each good short face T assign one of its vertices v_T and let s_T be the sum of its three squared-side excesses. All its sides are in [1,3/2]; the previous strain proof gives sum_T s_T <= 50 E. Define S_p as the sum of s_T for which |v_T-p| <= 2r+2. Disjoint open half-unit disks around original centers in such a radius fit in a disk of radius 2r+5/2 <= 3r, so at most 36 r^2 centers contribute to any one face. Thus sum_p S_p <= 1800 r^2 E; the number with S_p > tau is at most 1800 r^2 E/tau.

Exclude centers at distance <= 2r+2 from V, costing at most 36 r^2 |V| by the same packing bound. Exclude centers at distance <= 2r+2 from boundary(K): their half-unit disks fit in the radius-(2r+5/2) neighborhood of boundary(K), of area <= 2(2r+5/2) P(K) + pi (2r+5/2)^2. Using P(K)<=pi D and 2r+5/2<=3r gives at most 24 r D + 36 r^2 such sites. This proves the claimed exceptional count.

For a remaining p the entire open disk U is inside K, and every face whose interior meets U is good short. To see this, connect a generic interior point of such a face in U to a point near p in a face incident to p, by a polygonal path in U crossing edges transversely away from vertices (finite triangulation). The starting face is good short because p is not in V. If a first nongood-short face occurred, its shared edge with the preceding good-short face has endpoints at distance <= 2r+3/2 from p, contradicting avoidance of V. Moreover every face encountered has diameter <= 3/2, so its assigned vertex is within 2r+2 of p. The sum of their strains over ALL faces meeting U in their interiors is at most S_p<=tau. These faces form an edge-connected family by the same path argument.

## 2. Rounding directed edges coherently

For a good short face T, the valence proof gives that each angle differs from pi/3 by at most 3 s_T and has sine > 1/3. Fix one oriented edge of a face incident to p; use its direction as the first unit direction of a triangular lattice Lambda_p through p. Consider angular directions modulo pi/3, so reversal does not change a class. Within any face the angular distance (on R/(pi/3)Z) between two side directions is at most 3 s_T by the angle estimate. Along an edge-adjacent simple path of faces (no repeated face) from the reference face to any other face, transport through the common edge. The triangle inequality on the quotient circle gives that every edge direction in the family is within 3 sum_T s_T <= 3 tau of the reference class. Since 3 tau < pi/6, every oriented edge has a unique nearest of the six unit lattice directions. Denote its rounded vector by w(e); reversal negates it. For each directed edge vector e, belonging to a good short face T in the family,

    |e-w(e)| <= (|e|-1) + 3 tau <= s_T/2 + 3 tau <= 4 tau.

In each face, the sum of the three consistently oriented rounded vectors is a vector in the triangular lattice difference group, of norm <=12 tau <1 since the original edge vectors sum to zero. The minimum nonzero lattice norm is 1; hence the rounded sum vanishes exactly. This step removes all rounding ambiguity and does not assume a global phase in advance.

## 3. Integrating the chart

On each face T meeting U in its interior, let A_T be the unique linear map taking two independent edge vectors from one vertex to their rounded vectors. The third edge is automatically mapped to its rounded vector by the exact sum identity. On a shared edge the two maps agree on its tangent. For any vector x=a e+b f in the two-edge basis, |a|,|b|<=3|x| because both edge lengths are at least 1 and the included angle has sine >1/3. Thus

    |(A_T-I)x| <= 4 tau (|a|+|b|) <= 24 tau |x|.

The piecewise constant linear vector-valued differential A_T dx integrates to a well-defined F on U with F(p)=p: integrate along piecewise straight paths, using either adjacent map on any edge. For a closed polygonal loop in the disk, triangulate its filled polygon (or decompose into simple polygons), then subdivide by the finitely many triangulation edges. The integrals around every resulting polygonal cell vanish since its map is constant; common edges cancel because tangent values agree. Thus path independence holds. F is continuous and affine on each intersection of a face with U. Integrating along the straight segment from x to y proves the displayed Lipschitz bound. In particular F is injective, as 24 tau <1.

For an original site q in B(p,3r/2), choose a graph path from p to q in the original triangulation, all of whose vertices lie in U. Indeed follow a polygonal path from p to q in B(p,3r/2) through consecutive faces; choose their edges to connect vertices, using good-short diameters <=3/2. All vertices of these faces lie within 3r/2+3/2 <2r (r>=4). Each graph edge integrates to its rounded lattice vector. Hence F(q) belongs to Lambda_p. The same argument applies to the vertices of every face meeting B(p,3r/2): the path crosses that face and all its vertices are in U. More explicitly the graph paths may use the larger disk U for these last vertices, without any need for a smaller radial bound.

Every lattice point z in B(p,r) has a preimage in the closed disk of radius 3r/2: write g(x)=F(x)-x, so g(p)=0 and g is 24 tau-Lipschitz. The map x -> z-g(x) maps that closed disk into itself because r+24 tau*(3r/2) <3r/2 and is a contraction. The fixed point x satisfies F(x)=z and lies strictly inside the disk. A face containing x has all vertices in U, and they map to lattice points with pairwise unit differences. Such an image face is a unit equilateral triangle whose only lattice points are its vertices (e.g. in a lattice basis it is one elementary triangular face). As its affine map is invertible by the norm bound, x is an original vertex. This works also for points on shared edges. Injectivity proves uniqueness. The norm estimate with y=p gives both displacement bounds.

## 4. Limits of the conclusion

The prior global-optimality insertion and Delaunay strain estimates are the only optimality inputs; the chart itself is a finite piecewise-linear geometric argument. It is an original-site correspondence, not a replacement by another minimizer. It upgrades bounded local strain and valence control to a coherent local phase over a radius tending to infinity with an absolute error tending to zero. No equality of any original edge is forced: even a uniformly dilated triangular disk satisfies the chart conclusion with positive strain on every edge. A next obligation is to connect overlapping charts to an exact rigid boundary or to extract positive integer surplus from their very small strains without changing cardinality or increasing diameter. The unrestricted root remains open.
