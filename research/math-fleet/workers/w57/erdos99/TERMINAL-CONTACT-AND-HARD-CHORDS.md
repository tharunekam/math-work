# Terminal two-contact refinement and hard diameter chords

2026-12-09 UTC, w57 generation 3. Written mathematical proofs, not independently reviewed or Lean verified. Inputs: original chord count (DIAMETER-COUNT.md), one-sided cyclic charging and TWO-CONTACT-PHASE-EXTENSION.md. The original optimizer is not replaced in the statements.

## A. Tangent contacts at diameter endpoints

Let A be finite one-separated of diameter D>=1, with k unit triangular lattice phases, and 0<=e<=1/40. Write H_2 for ORIGINAL diameter endpoints having two distinct unit neighbors within e of at least one common phase. Then

    |H_2| <= k [(56*pi+48) D max(D^(-1/3),sqrt(10e))
                  +12*pi D sqrt(e)+6].                         (1)

For each phase, classify endpoints with such a pair of contacts into those with at least one nontangent rounded pair, and the remainder. For the first class the preceding two-contact lemma gives distance <=10e to the phase; apply the cyclic endpoint bound with radius 10e<=1/4.

For the second class choose a pair y,z. Their distinct rounded labels a,b satisfy |a-b|=2, so a=c+u,b=c-u, where c is a lattice label and u is one of the six unit lattice directions. The preceding lemma's averaged squared-distance residual gives |x-c|<=sqrt(3e). Choose an arbitrary original diameter partner q of x and put v=(x-q)/D. For a unit neighbor y, expansion of |y-q|^2<=D^2 gives v dot (y-x)<=-1/(2D); likewise for z. Inserting y=c+u+eta_y, z=c-u+eta_z, with |eta_y|,|eta_z|<=e, gives

    |v dot u| <= sqrt(3e)+e-1/(2D) <= 2 sqrt(e).

At e=0 the tangent class is empty. Otherwise each v lies in one of six arcs about the two perpendiculars to the three unoriented lattice directions, each of angular radius arcsin(2 sqrt(e))<=pi sqrt(e). For distinct endpoints the chosen unnormalized diameter vectors are one-separated by (3) of ONE-SIDED-NEAR-PHASE-CYCLIC-CHARGING.md, so angular separation is >=1/D. Each arc contains at most 2*pi*D*sqrt(e)+1 vectors. Sum the two class bounds over the k phases (overcounting is harmless). This proves (1).

For fixed k,K and e<=K/D, (1) is O(D^(2/3)), improving the O(D^(3/4)) bound obtained by enlarging all phases to radius 4 sqrt(e). Every original triangle-free global optimizer therefore has at least D-O(D^(2/3)) original diameter endpoints with at most one exact unit neighbor in each phase. No new phase-alignment hypothesis is obtained.

## B. Simultaneous deletion of simple diameter chords without introducing triangles

Let A be an original triangle-free globally optimal finite one-separated set, of diameter D>1. Use its original exact unit graph U and diameter graph G. Call a diameter endpoint simple when deg_G(x)=1 and deg_U(x)<=1. Call a diameter edge hard when neither endpoint is simple.

**Claim:** the ORIGINAL hard diameter graph has at least ceil(D) edges, hence at least ceil(D) endpoints. This does not require that the original unit graph be connected or contact-minimal.

For each nonhard diameter edge choose one simple endpoint, and let S be the chosen vertices. Since each has exactly one diameter partner, no diameter edge has both endpoints selected, and every partner q of a chosen vertex lies outside S. Move only S. The induced unit graph on S has maximum degree one; its components are singletons and pairs. All movements below can be chosen simultaneously with arbitrarily small displacement.

For an isolated selected vertex x with no unit neighbor, move a small positive amount towards its diameter partner q. If x has a sole unit neighbor y (necessarily fixed), move x on its unit circle about y. Put u=x-y, v=x-q. The diameter inequality for y,q gives v dot u>=1/2. The derivative at angle 0 of the squared distance from y+R_theta u to q is 2 v dot Ju, where J is rotation by pi/2. If nonzero, choose the rotation sign making it negative. If zero, v is parallel to u and the positive dot product implies v=D u, so y-q=(D-1)u. Then the new squared distance to q is D^2-2(D-1)(1-cos(theta))<D^2 for sufficiently small nonzero theta. In every case the original contact is preserved and the unique diameter distance strictly decreases.

For a selected pair x,y joined by a unit edge, both have no other unit neighbor. Let v=x-q and w=y-r be their respective diameter vectors, with q,r fixed. They cannot be antiparallel, because |v-w|<=|x-y|+|q-r|<=1+D<2D. Translate both by -t(v+w) with t>0 sufficiently small. The derivatives of their squared diameter distances are both -2(D^2+v dot w)<0. Their mutual unit edge is preserved.

Finiteness gives a common small positive scale for all chosen rotations, movements and translations such that every originally nonunit pair remains strictly above one and every originally nondiameter pair stays strictly below D. All original unit contacts are preserved (indeed no unit edges cross distinct moving components except the fixed anchors explicitly handled). All nonhard diameter edges strictly shorten, and hard diameter edges stay at D since neither endpoint is moved.

The moved set has exactly the original cardinality, is one-separated, and remains triangle-free because its exact unit graph is unchanged. If there are no hard diameter edges, it has strictly smaller diameter, contrary to true global optimality. Otherwise its diameter is D and it is a new global optimizer, with diameter graph precisely the original hard edge set under the natural site bijection. Apply the already verified original-optimizer diameter-chord lower bound to this new triangle-free optimizer. It gives at least ceil(D) diameter edges. Thus the hard-edge count is a necessary condition on the ORIGINAL optimizer. The classical planar diameter graph edge bound gives the stated endpoint count as well. This use of a new minimizer is legitimate for a counting inequality about the original, not as an assertion that a triangle in a new minimizer would be present in the original.

A useful combined consequence is that at least D-O(D^(2/3)) original hard endpoints have at most one aligned unit neighbor per phase in the regime of A. Each such endpoint either has original diameter degree >=2 or original unit degree >=2. For k=1, those in the second class outside the smaller phase neighborhood have an exceptional-exception exact unit edge. Every original diameter endpoint has unit degree at most three in a triangle-free set: all unit-neighbor vectors lie in the open inward semicircle (the projection inequality above), and their mutual angular separation is strictly greater than pi/3, ruling out four. This is independent of optimality.

## Remaining gap

Hard endpoints with several diameter partners can still have only one unit contact. A many-partner leaf may be trapped between its diameter normals; the simple-endpoint construction does not move it. No bound on the number of such endpoints, on global phase alignment, or on the nonunit matching follows unconditionally. The unrestricted exact universal root is open. These arguments are written mathematics only; no new native proof acceptance is asserted.
