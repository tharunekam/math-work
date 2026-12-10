# Global angular phase lift and low-cost direction grains

2026-12-10 UTC; w57 generation 3; run w57-erdos99-20261205.
Written mathematics, not independently reviewed or Lean-verified.
Uses DELAUNAY-CHARGE-TRANSPORT.md (integerization lemma) and the prior written original Delaunay strain budget. No common lattice phase or all-original exact triangle is assumed.

## 1. Medial corner graph and angle increments

In a nondegenerate planar triangulation of a convex polygon, including any collinear boundary sites, form the graph M with one node at the midpoint of each original triangulation edge, and one arc for each triangle corner, joining the midpoints of its two incident edges. Draw the arcs as the three internal midsegments of each triangular face. The graph is connected, embedded and has bounded faces of exactly two types: the midpoint triangles for the original faces and the cyclic midpoint polygons around original interior vertices. Around a hull vertex the analogous polygon is open to the unbounded face. This follows by subdividing each original triangle into four small triangles: the central small triangle is a face of M and the remaining small triangles glue across original edge halves at their common original vertex. It also holds for a triangulation consisting of just one triangle. The boundaries of all bounded faces generate the cycle space, with integer signs.

Orient each corner arc in the counterclockwise cyclic order of the three edge midpoints of its face F. Write v for that corner, a(F,v)=3 angle_F(v)/pi -1. Let theta(e) denote the orientation of the unoriented ORIGINAL edge e in units of pi/3 modulo 1. As the counterclockwise boundary of F turns at v, its edge direction turns by pi-angle_F(v). Consequently on the corner arc e->e',
    theta(e')-theta(e) = -a(F,v) modulo 1.
The sum of -a around a midpoint triangle is zero. The counterclockwise midpoint polygon around an interior vertex traverses the incident corner arcs with opposite orientation, so its sum is +Q(v)=6-d(v), an integer but possibly nonzero. This gives a precise obstruction to a real-valued lift of the small increments.

## 2. Integer correction and global potential

In the incidence flow of DELAUNAY-CHARGE-TRANSPORT.md, take the cost-preserving integerization with unit costs, before or after directed cycle deletion. Write k(F,v) as the signed integer flow from F to v, using negative sign for reverse-oriented flow and zero for omitted arcs. The proof gives
    sum_(v in F) k(F,v)=0,
    sum_(F incident to v) k(F,v)=Q(v) (interior v),
    sum_(F,v)|k(F,v)| <= W := sum_(F,v)|a(F,v)|.
Only the combined hull divergence was specified, and no individual hull divergence is needed for the midpoint graph.

Define the corrected corner increment b(e,e')=-a(F,v)+k(F,v). It has zero sum around every bounded face of M by the above exact identities, hence zero signed sum around every closed walk. Integrate it from a fixed base edge to a global real-valued potential H on all edge midpoints, choosing the base value congruent to theta. Because k is integer and the original angular congruence holds on every arc, H(e)=theta(e) modulo 1 for every original edge. Moreover
    sum_(corner arcs)|H(e')-H(e)| <= 2W,
    # {corner arcs : k(F,v) != 0} <= W.
Outside the latter set the increments are precisely the normalized negative angular deviations. This is a global real angular phase lift, with a linear bound on the cost of the integer corrections; it is NOT a positional lattice chart.

For an original optimizer, the preceding geometric budget gives
    W <= 1350 E/pi + 4(B+L) = O(D).
Thus both total variation of H and the number of correction arcs are O(D), including the full Delaunay triangulation and regardless of its cocircular choices. No geometric regularity of the boundary is needed.

## 3. Coarea partition into connected direction grains

Let 0<eta<=1/8. Partition the real line into bins of width eta using a common shift t uniform in [0,eta). For any two real values x,y, the probability of different bins is at most min(1,|x-y|/eta), because a boundary must lie between the values. Average over t. There exists a shift, avoiding the finite set of endpoint coincidences, for which at most 2W/eta corner arcs join different bins. Delete every original triangle having such a corner arc, and also every bad/long face or good short face with squared-side gap sum >= eta. The total number deleted is at most
    N <= 2W/eta + B+L + 50 E/eta.
Every retained triangle has all three midpoint potentials in the same bin, all side lengths in [1,sqrt(1+eta)), and remains an actual ORIGINAL triangle. An edge-connected component of retained triangles has a single bin: two triangles sharing an edge share the same midpoint potential. Hence each component has a common rotation (bin midpoint times pi/3), such that the direction of every oriented edge is within eta*pi/6 of one of the six directions of the rotated triangular lattice. All edge lengths differ from 1 by at most eta/2. The Euclidean error in nearest signed unit lattice increment is therefore <= (1/2+pi/6) eta < 2 eta. The chosen direction is unique since the angular halfwidth is <pi/6. Oppositely oriented edges round to opposite increments. On every retained face the three rounded increments sum to a lattice vector of norm <6 eta <1, so the sum is exactly zero.

The number of deleted original faces is O(D/eta), and total number of exposed edge incidences of the retained components is at most b_hull+3N=O(D/eta). Indeed each edge of the full triangulation either has two incident faces or is a hull edge; an exposed retained edge is next to a deleted face or the hull. An internal adjacency between two retained faces cannot connect different components. In particular all but O(D/eta) original faces belong to one of these direction grains. There is no assertion that the number of distinct orientations is bounded or that every loop inside a grain has zero translation period.

## 4. Mesoscopic population without pointwise chart hypotheses

Fix S>=1. Any retained edge-connected component of f faces has area >=a0 f, a0=sqrt(3)/4, by the good-face area bound. Let p be the number of its exposed boundary edges. Its total boundary length <=sqrt(1+eta) p. Even for holes or vertex pinch points, the outer boundary is a closed walk, its convex hull has perimeter <= the walk length, and its area contains all component faces. Equivalently one can sum the standard planar polygonal isoperimetric bound over outer boundary circuits. Thus a0 f <= (1+eta)p^2/(4 pi). For f<=S, this implies f <= sqrt(S)*sqrt((1+eta)/(4 pi a0))*p. Summing over such components shows that all small components together contain O(D sqrt(S)/eta) original faces. (The outer-boundary walk can be taken in the finite plane graph of the component; any repeated edge only increases its length. Since all component edges belong to triangles, the outside face boundary consists of exposed edges.)

For example eta=D^(-1/4), S=D (large D) yields only O(D^(7/4)) original faces deleted or in components of <=D faces. As the total number of original faces is asymptotic to 2n with n comparable to D^2, almost all original faces lie in connected direction grains of >D faces with directional and edge-length error O(D^(-1/4)). Their shapes need not be disks; this is complementary to the local logarithmic disk charts. For each component, rounding has zero triangular-face periods exactly; nonzero periods around holes remain possible.

## Scope

This is a controlled cut and orientation-coherence result on the ORIGINAL triangulation. The angular charge correction accounts for rotational holonomy but cannot by itself account for translational/Burgers periods, or guarantee that rounded original sites remain separated from other components. In particular one cannot infer an exact triangle in the original optimizer from a unit triangle in a rounded grain. The original positive-density nonunit matching is compatible with tiny strain inside a single grain. To exploit these grains for the unrestricted root, seek a bound on translation periods and on the original diameter-terminal population outside few coherent grains, or a genuine fixed-cardinality exchange. No native geometry proof, root proof or upstream filing claimed.
