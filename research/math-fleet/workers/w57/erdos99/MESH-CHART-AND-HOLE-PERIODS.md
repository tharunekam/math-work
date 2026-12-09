# Linear-length mesh charts and rhombic hole periods

2026-12-09 UTC, w57 generation 2. Written mathematics only, not Lean-verified or independently reviewed. Inputs: NEAR-PERFECT-TRIANGLE-PACKING.md (ac71d433bad8764dd54bb498ad2f971661fa6417) and EXTERIOR-DIRECTION-DISPERSION.md. The first result concerns every original optimizer; the second is a separate planar patch lemma.

## 1. Improve the local mesh condition from delta*k^4 to delta*k^2

Use the same short graph, bad vertices, square Q of side k>=40 with no bad site in Q^{+10}, and covered open square Q^{+8} as in NEAR-PERFECT-TRIANGLE-PACKING.md. All its triangular faces have sides in [1,R], R=1+delta<=21/20, and corner angles within 4delta of pi/3. Their areas are at least 1/4: the two adjacent side lengths are >=1 and the sine of their included angle is >=1/2.

The face-adjacency paths used to construct a chart can be taken to have length O(k), not O(k^2). Indeed, for two triangular faces whose interiors meet an open square Q^{+a} with a<=6, choose interior points of both faces in that square and a generic straight segment joining them there. Its length is <=sqrt(2)(k+12)<2k for k>=40. Every triangular face whose interior the segment meets lies wholly in the closed R-neighborhood of the segment (the triangle's diameter is <=R). This capsule has area <=2R(2k)+pi R^2<5k. The interiors of the faces are disjoint, so there are at most 20k such faces. Use the loose bound 40k to allow any integral rounding. The segment may be chosen to avoid all mesh vertices, meeting successive faces across whole edges. Thus the graph on faces meeting Q^{+6} has a face-adjacency path of at most 40k faces between any two of them.

Choose one rotated triangular lattice phase by the direction of a fixed base edge in this face set. Propagate the phase estimate of the preceding note along the above paths, using at most 4delta per face. Every edge of the face set has phase distance <=160delta*k from the chosen phase. For

    delta*k^2 < 1/50000,                             (A)

round each edge vector to its nearest unit lattice vector, consistently with signs. The angular distance is <pi/6 and the vector error <=161delta*k, denoted eta. Each triangle's rounded increments sum to a lattice vector of norm <=3eta<1 and hence sum to zero.

Now integrate on the graph K_big formed by all faces whose interiors meet open Q^{+4}. Every vertex of K_big lies in Q^{+6}, so every simple graph cycle encloses a region contained in Q^{+6}, tiled by triangles of the above face set. The preceding note's cycle cancellation argument gives exact rounded periods zero on K_big. This graph is connected and admits a single chart q with q(x0)=x0 for a base vertex of the smaller graph K_small of faces meeting open Q^{+2}.

For x in K_small, both x and x0 are strictly inside Q^{+4}. Select faces of K_big incident to x0 and x respectively and interior points arbitrarily near those vertices inside Q^{+4}. A generic segment between the two points traverses at most 40k faces as before. In the resulting face sequence, select one vertex of each shared edge; within each face the incoming and outgoing selected vertices are connected by at most one graph edge. Including x0 and x as the two endpoints gives a graph walk of at most 40k+1 edges in K_big. Thus

    |q(x)-x| <= (40k+1)*161delta*k < 10000delta*k^2 < 1/4.

The chart is injective on K_small; injectivity on the bigger graph is not required. All six neighbors of every original site in Q belong to K_small, and the six unit lattice directions are realized bijectively there. The three-color lattice triangle partition from the previous note therefore gives original short triangles covering every site farther than 3 from the boundary of Q. The local proof is otherwise unchanged.

Applying the same random translated square partition and bad-site count as before, the improved theorem is

    3t >= n-12n/k-200(3n-e)k^2

for k>=40 under (A), instead of the former delta*k^4 smallness condition. The t triples are disjoint ORIGINAL triples of side lengths in [1,1+delta]. There is no replacement or exact-triangle inference.

For every original optimizer with D>=160, (3n-e)<=7n/(D delta). For example, for delta=1/sqrt(D), k=floor(D^(1/6)), condition (A) eventually holds and the uncovered fraction is O(D^(-1/6)). For delta=(log D)/D, k=floor((log D)^(1/3)), the loss is O((log D)^(-1/3)). In this last case a hypothetical triangle-free optimizer has a matching of (1/3-O((log D)^(-1/3)))n original strictly nonunit edges, each excluding simultaneously all squared-distance denominators q<1/(2delta+delta^2)~D/(2 log D). As before, this improves the proportion of exceptional sites tolerated at a slightly weaker arithmetic cutoff, not the fixed 8/D result.

## 2. Independent exact rounding-period criterion for rhombic patches with holes

Let P be any finite edge-connected planar union of unit rhombic faces at original one-separated triangle-free sites. Its graph consists of all vertices and edges of those faces. It need not be simply connected and need not fill its convex hull. Use the opposite-edge tracks restricted to P. Every track is a path of parallel unit edges, since the midpoint path has strictly monotone normal coordinate (the previous track argument); there are two ends at boundary-edge midpoints, counted with incidences. Fix an orientation u_T for the edges of every track T and choose a unit direction U_T of a common rotated triangular lattice, with error e_T=|u_T-U_T|. Assign a signed rounded increment to each oriented edge using its track's U_T, so the opposite increments cancel on every original rhombic face. This assignment does not require a disk or a common track-cut potential.

For each bounded face H of the patch graph which is not one of its selected rhombi, let w_H be its oriented boundary walk, counting any repeated edge incidence. Its original increments sum to zero. Its rounded period p_H is a triangular-lattice vector and has

    |p_H| <= sum_{oriented incidences e in w_H} e_{T(e)}.       (B)

Every incidence in this sum is a track end. If the right-hand side of (B) is <1 for EACH such complementary bounded face, then all their periods are zero. Summing oriented face boundaries in the interior of any simple edge cycle cancels every internal edge (equivalently use the planar cycle-space generation by bounded faces). All closed walks decompose into simple cycles and reversals; thus the rounded increments integrate exactly to a single translated lattice chart on the full graph, even with holes. In particular if every complementary bounded face boundary has length <=h and e_T<=epsilon with h*epsilon<1, there is no rounding-period obstruction. A large sum of errors across the full patch is allowed.

A stronger individual cycle formula is available. Realize each track as the piecewise-linear midpoint path and extend it at each end a tiny distance across its boundary edge along the fixed oriented normal Ju_T, consistently with the monotone orientation. The extended endpoints are off the primal graph. For isolated zero-length tracks one may extend on both sides of their midpoint; in this rhombus-union case every edge belongs to a face, so this convention is unnecessary. Choose the extensions small enough that they meet no other primal edge. Every crossing of the extended track with the primal graph is transverse, with the same sign relative to a primal edge oriented by u_T; at the midpoint joints the track lies locally on opposite sides of the crossed edge.

Let C be any simple oriented primal edge cycle. Its signed net number c_T(C) of u_T-oriented track edges, counting traversal in the reverse direction negatively, is in {-1,0,1}. In fact by Jordan separation the algebraic intersections of the extended track with C equal (up to one common sign convention) the difference of its two endpoint inside indicators: every entering crossing is followed by a leaving crossing, except for the net endpoint difference. The sign convention is consistent because track traversal is everywhere strictly increasing in Ju_T across edges oriented by u_T. The original boundary sum is zero, hence the rounded period satisfies

    p(C) = sum_T c_T(C)(U_T-u_T),
    |p(C)| <= sum_{T: exactly one extended endpoint inside C} e_T.   (C)

This gives a sharp sufficient small-error condition: if the TOTAL sum of distinct track errors is <1, every simple cycle has zero period, regardless of the number or geometry of holes. Conversely any nonzero rounded period on a simple cycle requires at least one unit of total error on tracks with exactly one endpoint enclosed. Tracks with both ends on the same side of C make no contribution, even if their midpoint paths cross C repeatedly.

Once the exact chart q exists, a coarse uniform positional bound follows without the disk assumption. A simple primal graph path uses at most the number of primal edges in each track. If the original patch has diameter <=D, a track has at most 1+2D/sqrt(3) primal edges, since each link advances the normal coordinate by >sqrt(3)/2. Thus

    |q(x)-x| <= (1+2D/sqrt(3))*sum_T e_T

when the chart is anchored at x0. If this bound is <1/2, all original sites round injectively and the rounded patch is one-separated with every patch contact preserved. Its rhombi now have a unit diagonal, so any triangle obtained this way belongs to the ROUNDED patch. The much sharper disk bound sum_T e_T from EXTERIOR-DIRECTION-DISPERSION.md need not follow from period vanishing alone, because tracks connecting different boundary components need not separate the patch.

## Scope

The linear-length chart and original-site near-perfect packing improve a quantitative necessary condition on every large triangle-free optimizer. The separate hole-period criterion removes one topological obstruction to coherent lattice rounding of a rhombic region. Neither guarantees that the original sites already lie on a lattice, that a rounded region can replace original sites while preserving outside separation, or that a replacement has strictly smaller diameter. No root proof, independent review, Lean compilation or native acceptance claimed.
