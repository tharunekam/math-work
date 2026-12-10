# Inherited contact skeleton: linear short-edge interface and rhombus localization

w57 generation 3, 2026-12-10 UTC. Written mathematics, not independently reviewed or Lean-verified. Inputs: DIAMETER-COUNT.md (verified hereditary row-count transfer), RHOMBUS-TRACK-DEFECTS.md (original geometric localization), and the accepted n/12 matching of W57DenominatorMatchingTwelve.lean. All claims about short edges below refer to ORIGINAL coordinates.

Let A be an original triangle-free n-point one-separated global optimizer with D>=160. Choose the dominated contact-minimal optimizer B as in DIAMETER-COUNT.md, i.e. its active unit and diameter label pairs are subsets of A's. Let S be the labels having unit neighbors in B, s=|S|, m its unit pairs, k its unordered diameter pairs. The established choice has S connected, all its diameters internal to S, and 2s<=m+k+2. Draw ONLY those m inherited unit edges on their ORIGINAL labels in A, yielding G. It is a connected triangle-free planar straight unit graph, even if A has additional contacts not drawn. Its diameter is D, since the k inherited diameter pairs are original diameter pairs. No assumption about the original S being a contact-minimal optimizer at size s is made. The inequality in m,s,k is a label count, hence is unchanged by drawing G in A. In particular it does not require preservation of the cyclic order of the embedding between B and A.

Write b for the original drawing's exterior walk length and e for sum(length(F)-4) over bounded faces. A bounded face has length at least four, with length four exactly a simple unit rhombus (any bounded face has a cycle, and triangle-freeness excludes a cycle shorter than four). Euler and edge incidences give m=2s-2-(b+e)/2. Hence b+e<=2k. Both traversals of a bridge are counted. Let P be the total lengths of exterior and nonrhombic bounded face walks. Since length(F)<=5(length(F)-4) for integer lengths >=5,

    P <= b+5e <=10k <=10 pi D.                           (1)

The last bound follows because the 2k distinct oriented original diameter vectors lie on the radius-D circle at pairwise chord distance >=1, by the crossed-distance argument in DIAMETER-COUNT.md. Their successive arc lengths are therefore >=1. Let Z be the original labels of G incident to the exterior or a nonrhombic face. Then |Z|<=P.

## Interface for original short edges

Set a=1+8/D<=21/20. Every original strictly nonunit edge of length <=a has relative interior in a unique open face of G. Indeed a proper crossing with a unit edge would express the intersection as the means of independent random endpoints of the two segments. Their expected squared cross distance would be at most (a^2+1)/4<1, contradicting original separation. No third original site lies inside either segment since both lengths are <2. Collinear overlaps and partial overlap of edges sharing an endpoint are excluded for the same reason. Thus a nonunit short segment is disjoint from the graph except possibly at its endpoints.

Any closed unit rhombus contains no additional original site: write a candidate point as a convex parallelogram combination of its four corners; the independent Bernoulli choice of the two unit steps gives squared distance expectation <=1/2, so some corner has distance <1. Hence a short nonunit edge lying in a rhombic face must join two of its corners and be its short diagonal (long diagonal >=sqrt(2)>a). The corresponding smaller rhombus angle theta lies strictly between pi/3 and 2 arcsin(a/2)<pi/3+10/D. This uses precisely the original geometry, not the coordinates of B.

Every original short edge from S to A minus S, including unit edges not drawn in G, has its endpoint in Z: its interior lies in a face of G by the same crossing argument and cannot lie in a rhombic face. Consequently deleting at most 10 pi D original core labels separates the original short-distance graph into its remaining core labels and off-core labels. In fact each original site has at most eight neighbors of length <=21/20: disjoint open disks of radius 1/2 at the site and all such neighbors fit into the disk of radius 31/20 about the site, so their total count is at most (31/10)^2<10. Thus the number of cross-core short edges is <=8P. This interface bound concerns actual positions and all original short edges, not just the contact graph of B.

## Matching dichotomy at the native narrow threshold

Let M be the accepted n/12 disjoint original nonunit matching (n>=23801). Partition it into M_R (short diagonals of inherited rhombic faces in A), M_O (both labels outside S), and all remaining edges M_X. Every edge of M_X contains a distinct vertex of Z, since an edge with a core endpoint outside Z must lie in a rhombic face. Therefore

    |M_X| <= P <=10 pi D,
    |M_R|+|M_O| > n/12 - 10 pi D,
    |M_R| > s/2 - 5n/12 - 10 pi D.                      (2)

The last inequality uses |M_O|<=(n-s)/2. Every M_R edge is in a different original rhombus, since a rhombus has at most one diagonal shorter than sqrt(2). All these diagonals and the M_O edges retain the accepted simultaneous rational denominator exclusion. No new cutoff or stronger count at 8/D is asserted.

More generally any vertex-disjoint original near-triangle family at the same threshold separates into triangles with all vertices outside S and triangles in distinct inherited rhombi, except at most P triangles: an open near triangle contains no graph edge (the empty triangle and noncrossing argument of RHOMBUS-TRACK-DEFECTS) and lies in one face; if it touches S but not a rhombic face, it contains a vertex of Z. The same proof works for any threshold a<sqrt(2) for which a^2+1<4 and a^2/3<1, including the prior asymptotic written triangle partitions. In particular, conditional on those written near-perfect triangle counts at a wider vanishing tolerance, all but o(n) original core vertices lie in near triangles localized to inherited rhombi. The exception includes the O(D) interface and the unmatched original labels.

## Significance and gap

The arithmetic obstruction can now be localized to nearly independent original populations: inherited near-rhombus diagonals and original sites outside the inherited core, with only O(D) mixed/interface exceptions. This is stronger than counting all nonrhombic/exterior localized triangles as a single uncontrolled class. The off-core labels are isolated in B, not necessarily isolated in A; no freedom to move them in A is asserted. The inherited core itself may have small or large relative size. Neither (2) nor the interface estimate establishes that the retained nonunit diagonals can be contracted simultaneously, or that the off-core population admits a profitable exchange. Thus this is an original-site structural dichotomy, not the unrestricted exact triangle theorem.
