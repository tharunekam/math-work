# A unit minor for every relative triangulation of the short-circle two-sheet model

Let K be the three triangulated Moore disks of degrees 2, 3, 5 with common embedded target circle C of L edges. Their interiors away from C use private vertices. The only triangles of K over an edge e of C have third vertices off C in their respective disk sheets; in particular there is no old triangle with all three vertices on C. Use the two normalized sphere maps described in TWO-SHEET-COLLAR.md. Their positive/negative disk-cover counts are (11,4,2) and (18,7,3) respectively, with signs (+,−,−). All target triangles in a chosen sheet have these coherent lift counts. Denote the normalized attaching spheres by S1 and S2.

Each sphere is tiled by the disk occurrences. The tile-boundary graph P is a connected planar graph embedded in S²; every interface separates two distinct tiles, one positive and the other negative. Each interface makes one full lap around C. Choose a target edge e=pq whose endpoints are not the common lap basepoint. Thus every lift of e in P is strictly inside its interface, with degree-two endpoints in P. Disk interiors do not map to C.

Fill the two spheres by finite triangulated PL three-balls. The allowed triangulations may have arbitrary interior vertices and arbitrary tetrahedron incidences, subject to these actual relative conditions:

* The boundary triangulations and maps over the old complex are the specified ones. Each old triangular face lifts by complete nondegenerate triangles, as prescribed.
* The quotient is a genuine simplicial complex, with the two ball interiors embedded disjointly, with all identifications confined to their prescribed boundary maps into K. In particular an interior triangle cannot be identified with a different interior triangle or with an old triangle. The vertices of each tetrahedron map injectively.
* The chosen short circle and its old simplices remain fixed. The proof makes no subdivision.

Under these hypotheses, if L−2<33, the top boundary of this fixed complex has a full-column determinant-one minor. In particular, every such filling of the original three-edge-circle model has an integral spanning two-tree.

## The counting argument at one old edge

Every lift of e in a normalized boundary sphere determines a connected corridor of tetrahedra, namely all tetrahedra containing that lift. Its edge link is an interval. Its two ends correspond to its two incident boundary triangles. Distinct corridors have disjoint tetrahedron sets because two different lifts of e cannot both occur in a tetrahedron with injective vertex map. Each of the 4+7 copies of the b disk has three interface laps and is adjacent to an a disk at every interface. This gives exactly 33 a–b corridors across both balls, counted once by their b end.

Write H for the closed star of a single a–b lift. Call this lift good when H meets P only in the chosen closed edge. If it fails, its intersection with P, a simplicial subcomplex, contains some additional vertex z. Indeed e is already present, and a second edge without an additional vertex is impossible. The image w of z is a vertex of C distinct from p,q, since z belongs to a tetrahedron also containing the chosen p and q. This forces the triangle {p,q,w} in that tetrahedron. The triangle has three vertices on C, so it is not an old target triangle. Its normalized preimage is an interior triangle and contains a unique lift of e. Consequently the same w cannot occur for a second corridor, in either ball. There are at most L−2 nongood corridors in total. At least one of the 33 mixed corridors is good.

## A connected cut in the original facet graph

Fix a good a–b corridor in ball B and let H be its closed star. P minus its closed lifted edge is path connected. The underlying interface edge is not a bridge because its two sides are distinct faces of a connected cellularly embedded planar graph. Both deleted endpoints are interior subdivision points of that interface. The rest of the interface reaches its two end vertices; all those vertices are still joined in the graph with the interface deleted. The argument includes a loop interface.

The connected set P minus the chosen lift avoids H and contains interior points of every other lift of e in B. Hence all the other corridors of that ball lie in one component Q of the tetrahedron facet graph after deleting the chosen corridor. For explicit justification, join interior points of any two other lifts by a compact path in P disjoint from H. In a sufficiently small neighborhood disjoint from the closed H, push the path into the ball interior and perturb it off the one-skeleton and across two-faces transversely. It then gives a walk among remaining tetrahedra across interior faces only. Every incident corridor is itself facet-connected and meets the neighborhood of its lift. There are other lifts, so Q is nonempty. All interior triangular adjacencies in the normalized ball are ordinary degree-two adjacencies in the genuine quotient.

Take Q as one part. Take the chosen corridor together with every other component of its deletion as the other. This second part is connected because the complete ball facet graph is connected and each additional component must meet the corridor by a facet. The second part contains the chosen corridor as its only corridor over e. Use the entire other ball as a third connected part. Every tetrahedron incident to any selected old triangular row containing e belongs to a corridor over e. Therefore the second part has contribution (1,−1,0) on the target a and b triangles at its ends and any target c triangle through e. It is unnecessary for the complement of the original corridor alone to have been connected.

## The determinant

Take a spanning tree of ordinary facet rows on each of the three parts. The resulting forest-incidence rows contract each component to a coordinate with unit pivots. Add the column of the special part to the other column of its ball. The remaining two sheet-total columns now have the original signed multiplicities, and the special column has the incident entries just computed. Up to column order the resulting matrix is

    1  11  18
   −1  −4  −7
    0  −2  −3.

Its determinant is 1. Those three actual old rows and the forest rows therefore select a full-column unit minor. The same determinant works if the good corridor is in the second sheet by recombining that sheet's two columns. The integral-acyclic top-dimensional complex then has an integral-acyclic spanning two-tree, by deleting the triangular rows of the unit minor and using the relative chain complex.

The old three-edge circle has only one third vertex. The argument also covers every L from 3 through 34 under the specified lap assumption. The count by itself is inconclusive for L≥35, for different sheet multiplicities, for nonminimal sphere maps with additional cancellations, or for additional singular identifications away from the old complex. It establishes no result on all integral-acyclic complexes or on the registered full original. Sources for the sphere classes and initial hypotheses are the local TWO-SHEET-COLLAR.md and DIRECT-DUAL-OBSTRUCTION.md.
