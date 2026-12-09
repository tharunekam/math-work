# Protected homology deletion realizes arbitrary finite-membership set cover

Written ZFC supporting mathematics, 2026-12-09. This integrates the independent review at 610fbc4c36ea221325665750541bfb765e9fb6ec, cleanup/w868-relative-pivot-rank-cover-20261209/README.md, of RelativeHomologyPivotDeletion.md (464d6dd998669650a777741aca7d4eadde97ca45). The review passes all five steps, independently reproduces the finite algebra regression, and proves the finite-dimensional rank-cover characterization, submodularity, harmonic greedy bound, and arbitrary-cardinal feasible-deletion pivot characterization. The construction below shows that even 3-partite graphs with identity lifts admit arbitrary finite-membership set cover as a protected homology deletion problem. Not Lean-verified; not an original existence proof.

## Theorem

Let I and J be sets, and let each i in I have a nonempty finite set S_i contained in J. There exists a simple 3-partite graph G with distinct designated edges e_j (j in J) and a protected spanning subgraph H=G minus all designated edges such that for every field F and D contained in J,
```
K(G minus {e_j : j in D}) = direct_sum_{i : S_i intersect D = empty} F z_i,
K(H) = 0.
```
Here K is the algebraic kernel of the oriented triangle-to-edge boundary, using the identity lift, and each z_i is an explicit finite nonzero cycle. The same graph works over every field. In particular, deletion outside H is feasible iff D meets every S_i. The graph has at most |J|+sum_i (4|S_i|+2) vertices plus |J| more vertices, in cardinal arithmetic, and size finite when I and J are finite.

## Construction

For each j choose two distinct vertices a_j,b_j, assigned vertex classes 0 and 1, and include their edge e_j. All pairs are disjoint. Choose an enumeration j_0,...,j_(m-1) of each S_i, with m>=1. The rim for i is the cycle of length 4m, in cyclic order
```
a_(j_0), b_(j_0), p_(i,0), q_(i,0), ...,
a_(j_(m-1)), b_(j_(m-1)), p_(i,m-1), q_(i,m-1).
```
All p and q are new private vertices in classes 0 and 1, respectively. Add two private apex vertices u_i,v_i in class 2, not adjacent to each other, and join each to every rim vertex. G is the union of these suspensions and designated edges, including edges with j in no S_i. All vertices except designated endpoints are private to one suspension. The displayed three classes are independent; hence G is K4-free. In particular G has a two-colour triangle-free edge cover: rim edges (classes 0-1) form one layer, apex edges (class 2 to classes 0 or 1) form the other.

The triangles of G are exactly the two cone faces over each rim edge of each suspension. Indeed every triangle must contain exactly one class-2 vertex. Its other two vertices are in that apex's own rim. If one of these rim vertices is private then any edge between the two is an edge of that suspension. If both are designated endpoints then their edge must be e_j for some j: all other rim edges of every suspension have a private endpoint. Both endpoints belonging to this rim implies j in S_i, so e_j is also an edge of this suspension. Thus no extra triangles occur, and all triangles have a unique suspension index. An unused designated edge participates in no triangle.

## Kernel calculation

Orient each rim cyclically. Use oriented faces [u_i,x_k,x_(k+1)] and [v_i,x_k,x_(k+1)] for its consecutive vertices. The private edge [u_i,x_k] is incident to exactly two faces, the preceding and following upper cone faces. The corresponding boundary equation makes their coefficients equal in a cycle. Thus all upper coefficients equal one scalar A_i; the analogous lower equations make all lower coefficients equal B_i. A private rim edge (there are 3m such edges) belongs to just the two faces above and below it; with the stated orientations its boundary equation is A_i+B_i=0. Therefore every cycle restricts to a scalar multiple of
```
z_i = sum_k ([u_i,x_k,x_(k+1)] - [v_i,x_k,x_(k+1)]).
```
The displayed chain is a cycle even along every designated edge, because the two signed cone contributions cancel. This holds in characteristic two as well. Distinct z_i have disjoint nonempty triangle supports. A cycle has finite support, hence only finitely many nonzero A_i. Conversely every such finite combination is a cycle. This proves the direct-sum identity for G without any assumption about the cardinalities of J or the number of suspensions meeting a shared edge.

Every cycle on G with specified edges removed extends by zero to a cycle on G. If D meets S_i, at least one rim edge of that suspension is removed, along with its two faces. Since z_i is nonzero on every face of that suspension and no other z_j has any of those faces, its coefficient in any surviving cycle is zero. If D misses S_i, all faces of that suspension survive and z_i remains a cycle. This proves the displayed residual formula, including K(H)=0 because all S_i are nonempty.

## Consequences for the independent review's optimization

For finite I, relative dimension h=|I|. The rank function r(D) is exactly the number of i with S_i meeting D; equivalently R_(e_j) is the coordinate subspace of V* spanned by the dual basis vectors for i with j in S_i. Thus arbitrary set-cover costs and overlaps occur already in protected homology deletion of 3-partite graphs. In particular the arbitrary finite submodular rank-cover instance arising from a set system is realized without any incidental deletions, because all nondesignated edges are protected. The ordinary weighted set-cover greedy analysis therefore cannot be improved by invoking K4-freeness or local window amenability alone. This does not assert sharpness of a particular approximation ratio in the full graph problem, nor any hardness result beyond this explicit reduction.

At arbitrary cardinality the least feasible number of deleted designated edges is exactly the transversal cardinal of the family (S_i). The prior cardinal bound |D|<=dim(K/K_H)=|I| is just choice of one j from each S_i in this class. No infinite cardinal subtraction is needed. Moreover if one wanted to obtain a witness of Erdős 595 through arbitrary complexity of protected deletion, this construction shows a limitation: even the entire range of finite-membership set cover occurs in graphs with a fixed two-layer triangle-free cover. Complexity of the homology deletion problem does not by itself force failure of a countable triangle-free cover.

## Exact finite regression

The accompanying protected_set_cover_check.js enumerates all 343 binary 3-by-3 incidence matrices with nonempty rows. It constructs the actual graph, checks the three vertex classes and enumerates all triangles independently, checking all 14,112 triangles against the intended cone faces. For all 2,744 possible designated-edge deletion subsets it computes exact binary boundary rank by elimination on BigInt bit vectors and compares nullity with the number of uncovered rows. Zero failed assertions. This is a finite regression of the construction, not a Lean proof.

## Status

The reviewed relative theorem and the review's rank-cover extension are supporting results. This new graph realization needs separate independent review and formalization. The registered infinite existence question remains open.
