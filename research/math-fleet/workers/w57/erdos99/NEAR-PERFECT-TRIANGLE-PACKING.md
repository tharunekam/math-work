# Near-perfect original-site triangle packing at slowly enlarged tolerance

2026-12-09 UTC, w57 generation 2. Written mathematics only; no Lean or independent review. Inputs: NEAR-UNIT-TRIANGLES.md (disk-overlap inequality), NEAR-FACE-PACKING.md (actual planar short-edge faces), DEFECT-MATCHING-SIX.md (original nonunit arithmetic obstruction). This concerns EVERY original optimizer, not the smaller hereditary core or the contact-minimal replacement. It strengthens the asymptotic packing fraction, but uses a tolerance larger than a fixed multiple of 1/D.

## Theorem

Let A be a one-separated planar set of n>=3 sites, diameter D>=160, with n>=pi D^2/(2 sqrt(3)). Let 0<delta<=1/20, R=1+delta, and e be the number of pairs at distance <=R. Put b=3n-e. For every real k>=40 satisfying delta*k^4<1/200000 there is a family of t pairwise vertex-disjoint ORIGINAL triples of sides in [1,R] with

    3t >= n - 12n/k - 200 b k^2.                 (1)

Consequently, for any sequence of original diameter optimizers with D->infinity and tolerances delta->0, D*delta->infinity, the maximum such packing satisfies t/n->1/3. In particular delta=(log D)/D is allowed. This is the optimal asymptotic fraction for disjoint triples, NOT an exact-triangle result.

## 1. Almost all sites have a full triangular fan

The straight short-edge graph G is simple planar of maximum degree six, by the previous short-edge lemmas for R<=21/20. Let F consist of its actual bounded triangular faces. A three-cycle has no other site in its closed triangle except its three corners: if p is a convex combination of its vertices with coefficients lambda_i, the weighted mean of squared distances from p to the corners is at most R^2/3<1. This uses sum_{i<j} lambda_i lambda_j<=1/3. Thus isolated sites inside a cycle do not cause ambiguity in the triangular face count. Euler/face-edge counting as in NEAR-FACE-PACKING gives

    |F| >= 2e+4-4n = 2n-2b+4.

A vertex is incident to at most six distinct bounded triangular faces: they occupy distinct gaps between consecutive incident rays. Call a site good if it is incident to exactly six such faces, bad otherwise. The number B of bad sites satisfies

    B <= sum_x (6 - number of F faces incident to x)
      = 6n-3|F| <= 6b.

A good site has degree exactly six and its six successive ray sectors are all occupied by triangular faces. It is an interior point of the closed union U of all these triangular faces. Any boundary point of U is either a bad vertex or lies in an edge of a triangular face with no triangle on its other side, whose endpoints are bad. Thus boundary(U) is contained in the closed R-neighborhood of bad sites. This assertion permits disconnected G and U; it is local to the finite planar triangular complex.

## 2. A local exact lattice chart of the near-triangular mesh

Use sup-norm square enlargement Q^{+a} by margin a. Let Q be a square of side k>=40, containing at least one site, and assume no bad sites in Q^{+10}. The open square interior of Q^{+8} has no point of boundary(U) because R<2. It contains a good site of Q, hence by connectedness is entirely in int(U).

Let T be the triangular faces whose interiors meet the open square interior of Q^{+6}. The face adjacency graph on T (adjacency across whole edges) is connected: join interior points of any two such faces by a generic segment in the open square; one may perturb the endpoints within their open intersections so as to avoid the finitely many vertices and lines of edges. The segment passes through successive face interiors across edges, all in T, as the square is covered by the triangular complex. Every vertex of T lies in Q^{+8}. The half-unit disjoint open disks about these vertices lie in a square of side k+17. Thus their count is at most 4(k+17)^2/pi<100k^2/2, and by the degree-six triangular incidence bound |T|<=2 times that count <100k^2.

For any triangle with side lengths a,b,c in [1,1+delta], each angle theta satisfies |theta-pi/3|<=4delta. Indeed

    |cos(theta)-1/2| = |a^2+b^2-c^2-ab|/(2ab)
                    <= (2+delta)delta.

The numerator is the difference of two sums of two nonnegative terms, each term at most (2+delta)delta after subtracting 1. On the resulting cosine interval contained in [0.39,0.61] the derivative of arccos has magnitude <2; more precisely <1.3, giving the displayed 4delta bound. Consequently the directions of any two edges of a face differ by at most 4delta in the phase circle R/((pi/3)Z), where sign and supplement make no difference. Along a face adjacency path, using its common edges, every edge of T has phase within 4delta|T| <=400delta*k^2 of a fixed base edge's phase. Fix the rotated triangular lattice unit directions with this base phase. Round each oriented edge of T to the nearest of its six unit vectors, consistently under reversal. Rounding is unique since 400delta*k^2<pi/6. The vector error is bounded by

    eta = 401delta*k^2

using length error <=delta and the chord bound by angle. In particular 3eta<1. Around every oriented triangle of T, the three rounded vectors sum to a vector of the triangular lattice of norm <=3eta, since the original edge vectors sum to zero. It must be exactly zero, because nonzero lattice vectors have norm >=1.

Let K be the edge and vertex graph of the faces whose interiors meet the open square interior of Q^{+2}. It is connected by the same segment argument and contained in Q^{+4}. Every simple cycle in K encloses a region entirely within Q^{+4}, by convexity of the square. That region is tiled by triangular faces of T: it lies in the covered open square Q^{+6}, and no triangular face interior can cross a cycle edge of the mesh. Summing oriented triangular face boundaries cancels the interior edges and proves zero rounded period on that cycle. Closed walks split into simple cycles and immediate backtracks, so rounded increments integrate exactly on K.

Fix a base vertex x0 of K and define q(x0)=x0. Integrate the rounded edge increments along paths in K, obtaining q(x) on a single translated triangular lattice, independently of the paths. Every edge of K is mapped to a unit lattice edge. A simple path from x0 uses at most |V(K)|-1<100k^2 edges. Comparing original and rounded path sums gives the simultaneous error bound

    |q(x)-x| <= 100k^2*eta = 40100delta*k^4 < 1/4.

It follows that q is injective on ALL of K: if q(x)=q(y) for distinct original sites, their original distance would be <1/2, impossible. This chart is only an auxiliary combinatorial coordinate system, not a modification of the packing.

Every site x of Q is good, and all six incident triangles and neighbors are in K (their interiors meet Q^{+2}). Its six neighbors therefore map bijectively onto the six unit lattice neighbors of q(x), by injectivity. This is essential: a lattice edge between arbitrary rounded points need not in general be an original short edge, but the full fan at such x realizes every lattice-neighbor direction.

## 3. Disjoint triangle partition in each good square

Partition the entire chart lattice into unit triangles as follows. With lattice basis u,v of angle pi/3 and coordinates (i,j), assign color i+2j mod 3. For each color-zero lattice site p take {p,p+u,p+v}. This is a partition: each color-one site has the unique anchor p=x-u and each color-two site the unique anchor p=x-v. All three mutual distances equal one in the lattice.

For each original site x of Q farther than 3 from the square boundary, consider the partition triple containing q(x). Its other two lattice sites are among the six unit neighbors of q(x), hence are q(y),q(z) for distinct original short neighbors of x in K. As R<2, y,z are also inside Q. At y the complete six-neighbor property in K shows that the unit lattice neighbor q(z) is an original short neighbor; injectivity ensures this is z. Therefore x,y,z form a triple of original sites with all sides in [1,R]. Collect all these triples, removing duplicates. Distinct partition triples are disjoint by injectivity, and they cover every site farther than 3 from the square boundary. No rounded site is used in the conclusion.

## 4. Global count

Tile the plane by half-open squares of side k with a common random translation uniform in a k by k fundamental cell. A given original site lies within distance 3 of a vertical or horizontal grid line with probability at most 12/k, by the union bound. There is a translation discarding at most 12n/k such sites; grid-line coincidences can be ignored as null events. Keep only squares with no bad site in their closed enlargement by 10. Any bad site is in at most four such enlarged squares, since k>=40, so at most 4B<=24b squares are discarded for this reason. Each square contains at most 4(k+1)^2/pi<8k^2 original sites by the half-unit disk packing bound. The additional loss is at most 192bk^2<=200bk^2. Empty squares do not matter. Apply sections 2-3 independently in each remaining nonempty square; the resulting triples cannot share sites across squares. Their union covers all nondiscarded sites, proving (1).

## 5. Consequences for actual optimality and original nonunit edges

The previous disk-overlap bound yields

    b Delta(delta) D^2 <= n(2D+2/sqrt(3)),
    Delta(delta) >= (12/25)delta.

For D>=160 this implies b<=7n/(D delta). The population hypothesis n>=pi D^2/(2sqrt(3)) holds for every original global optimizer by averaging translates of the unit triangular lattice in disks of diameter less than D, as in the pinned development. Thus (1) gives

    3t/n >= 1 - 12/k - 1400 k^2/(D delta).

For delta->0 and D delta->infinity choose k=floor(min((D delta)^(1/4),delta^(-1/8))). Then k->infinity, delta k^4<=sqrt(delta)->0 and k^2/(D delta)<=1/sqrt(D delta)->0. Eventually the hypotheses hold and t/n->1/3. For an explicit power example delta=D^(-2/3), k=floor(D^(1/9)), the error in the covered fraction is O(D^(-1/9)). The tolerance delta=(log D)/D also works, giving a nearly inverse-diameter tolerance with a slowly growing multiplier.

In a triangle-free original optimizer, choose one strictly nonunit edge from each of these disjoint triples. This is an ORIGINAL matching of size (1/3-o(1))n, with every length s in (1,1+delta]. Each such edge simultaneously excludes every rational squared-distance denominator q<1/(2delta+delta^2): q(s^2-1) would otherwise be a positive integer smaller than one. For delta=(log D)/D this denominator cutoff is asymptotic to D/(2 log D). Thus for any fixed epsilon>0, if deletion of at most (1/3-epsilon)n original sites leaves near-pair squared distances with pair-dependent positive integer denominators below that cutoff, every sufficiently large optimizer satisfying that quantization hypothesis contains an EXACT unit triangle: some disjoint triple avoids all exceptional sites and all its sides then equal one. This is conditional; neither the deletion bound nor quantization follows from global optimality here.

The constant-8/D formal n/14 and n/19 statements are separate: (1) does not improve their packing fraction at fixed D*delta=8. The near-perfect result only needs the bulk population inequality, not finer global optimality, and cannot turn approximate lengths into exact equality without additional input. No unrestricted root proof, Lean/native replay or upstream submission is claimed. Next: formalize the planar mesh chart (full fans, zero periods, injectivity and triangle partition), or use the larger arithmetic matching with a genuine global optimality constraint.
