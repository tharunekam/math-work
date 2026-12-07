# Odd diameter cycles and a four-length five-point restriction

**Claim.** Let A be a set of nine distinct points in the Euclidean plane realizing at most five positive distances. Some five points of A realize at most four distances.

The only case needing proof is that A realizes exactly five distances and every five-point subset uses all five. Under that assumption each single-distance graph has independence number at most four.

## The diameter cycle

Let D be the diameter. In the diameter graph on any subset, the number of edges is at most the number of vertices by the planar Hopf–Pannwitz bound. Every two vertex-disjoint diameter segments cross in their relative interiors, with each pair of endpoints strictly separated by the line through the other segment. These two standard facts are the geometric inputs for this paragraph.

The diameter graph is not bipartite, since one class of a bipartition of nine sites would have at least five members. Choose a simple odd cycle C. The induced graph on C has exactly its cycle edges, by the edge bound. A site outside C has at most one neighbour in C, because two such neighbours would give more edges than vertices on C together with that site. There is no edge between two sites outside C. Its line would have to strictly separate the endpoints of every edge of C, which cannot happen around an odd cycle.

If a site x lies outside C, remove x and its neighbour k, choosing any cycle vertex k if x has no neighbour. The remaining graph is a path together with leaves and isolated vertices. A bipartition gives an independent class of at least four sites, and x has no neighbour among them. Thus C contains all nine sites and the diameter graph consists exactly of this cycle.

## The shortest edges

Index the sites v_i cyclically by their diameter cycle, using residues modulo nine. Let [a,b,c] be det(b-a,c-a). With the edge v_i v_(i+1) held fixed, its orientations on v_(i+2),...,v_(i+8) have strictly alternating signs, because the line of the edge strictly separates each consecutive pair of those sites. The first and last signs agree. Cyclic invariance of the determinant shows that the signs of [v_i,v_(i+1),v_(i+2)] agree for all i. Reflection if needed makes these signs positive.

Fix C=v_i, A=v_(i-1), B=v_(i+1), X=v_(i+k) with 2≤k≤7. Write u=A-C, v=B-C, w=X-C. The determinant det(u,v) is negative. Both det(u,w) and det(v,w) are positive if k is even and negative if k is odd. The diameter edges give |u|=|v|. The following ring identity determines the comparison:

    |u+v|² (|w-u|²−|w-v|²) = 4 det(u,v) (det(u,w)+det(v,w)).

Therefore |X-A|<|X-B| for k even and |X-B|<|X-A| for k odd. In particular, fixing v_0 and writing d_j=|v_0-v_j| gives d_2<d_4<d_6<d_8 and d_7<d_5<d_3<d_1. Rotating indices shows every minimum-distance edge has diameter-cycle gap two. Gap-two edges form a nine-cycle. If one is missing from the minimum-distance graph, the latter is a subgraph of a path. A bipartition again gives an independent five-set. Consequently all nine gap-two distances coincide.

## Four squared chord values

Write z_i=v_(i+1)-v_i in diameter-cycle order. Set R=D², and write S>0 for the common squared two-step distance. For successive displacements u,v,w the equality |u|²=|v|²=|w|²=R and both two-step lengths give u·v=v·w=(S-2R)/2. The case w=u would give |u+v+w|²=R+2S>R, contrary to the diameter. Both u+w and v are perpendicular to w-u, a nonzero planar vector. Hence R(u+w)=(S-2R)v, by taking the scalar product with v. It follows that

* The squared three-step length is (S-R)²/R.
* The squared four-step length is S(S-2R)²/R², by summing the recurrence for u,v,w and v,w,x.

Every pair in the nine-cycle has unoriented gap one, two, three or four. Thus there are at most four positive distances, contradicting five.

## Consequence for finite coverage

It suffices to seed the classification of nine-site five-distance sets with five-site charts using at most four hues. There is no need for a branch in which all five-site restrictions already use all five hues. A further amplification to six-site four-hue charts would lose the genuine nine-site model IDs 49 and 286 from the original source. Both appear in the 57-row catalogue. The claim proved here is independent of that catalogue. Its current formal artifacts are an algebraic Lean candidate, a finite sign/order audit and the previously verified diameter infrastructure. A standalone kernel verdict for this complete theorem is still required.

## Relation to earlier work

Alon Amit and Claude (Anthropic), *The Largest Planar Seven-Distance Sets*, Hexagon 2610.00534v3, Lemma 8(3), give the odd-cycle/independent-set alternative for diameter graphs. Lemma 11, Steps 1 and 2, derives the alternating diameter path and the increasing two chord chains for a 13-cycle; Step 4 obtains regularity from equality of the sides. These ingredients overlap directly with the nonagon argument here. Section 6 of that paper also develops an extension search using circumcentres and old-radius circles. Public preprint and tagged data: https://hexagonmath.org/2610.00534v3 and https://github.com/alonamit1729/planar-distance-sets/tree/g7-v3/seven-distances.

The nonagon argument uses the minimum-length graph as a second independent-set test, and gives the determinant comparison and four rational squared values without trigonometric case splits. There is also a classical independent derivation for exactly five distances. Paul Erdős and Peter Fishburn, *Maximum planar sets that determine k distances*, Discrete Mathematics 160 (1996), 115–125, Lemma 2(vi), invokes their classification of convex nine-vertex pentadistance sets as a regular decagon minus one vertex or a regular eleven-gon minus two. In either case the remaining diameter graph is bipartite. This implies the same five-site corollary. The paper cited there for the convex classification is Erdős–Fishburn, *Convex polygons with five intervertex distances*, Geometriae Dedicata 60 (1996), 317–332. The formal candidates here use elementary algebra and the diameter crossing argument and do not import the classification as an axiom. https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Erdos2.pdf

## A rarity consequence for any odd diameter cycle

For n=2m+1 ≥ 3, suppose that the diameter graph is a cycle through all sites. The disjoint-edge alternation above has n−2 sites and n−3 sign reversals on the remaining path, with n−3 even. The identical comparison for consecutive two-step chords gives two strictly increasing chains of m squared distances at each site, one on each side of the diameter cycle. The two chains partition the other 2m vertices. Consequently a vertex has at most two neighbours at any one distance. Counting incidences at both endpoints of each edge gives at most n unordered pairs at every realized distance. Every distance is rare, and one strictly increasing chain exhibits at least m such distances. For n=9 the staged declaration `NineCycleFibers.physical_degree_le_two` expresses the mechanism using only the cycle edge lengths and the disjoint-edge crossing predicates.

If a general odd planar set has fewer than m rare distances, its diameter graph therefore fails to be a Hamiltonian cycle. Lemma 8(3) of the cited Hexagon preprint, or the proof in the first part of this note, gives m+1 sites avoiding the diameter. This comprises a majority of the sites and removes an attained distance. This form applies without a bound on the number of realized distances.

One can derive the graph alternative without a general odd-cycle extraction theorem. A vertex with one diameter neighbour can be added to a larger class of the bipartition obtained after deleting that edge's endpoints. In the remaining case every nonisolated vertex has degree at least two. The edge bound applied to the nonisolated support forces degree exactly two everywhere on it. Choose any cycle. No edges go between the cycle and the remaining sites. For an even cycle, a bipartition of the outside by the line of a cycle edge and alternating vertices on the cycle already give m+1 sites. For an odd cycle, any edge outside would have to strictly separate all successive cycle vertices. All outside vertices are isolated, and any non-Hamiltonian odd cycle again admits an independent (m+1)-subset.
