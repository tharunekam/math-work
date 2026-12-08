# All-centre vertex separators and robust triangle cores

Written ZFC supporting theorem, 2026-12-08. Extends AllCentreLinkCuts.md
from bounded edge cuts to bounded vertex separators of the alternate
paths of an individual link edge. This is not the original existence
proof and has not been checked in Lean or independently reviewed.

Let S be any family of distinct triangles of a simple graph G. A splitter
is a countable colouring of E(G) avoiding monochromatic faces in S.
For a vertex x, L_x(A) is the link graph of the faces of A at x.
Fix finite integers k(x) >= 0 and d(e) >= 0.

## 1. A sparse reverse-separator lemma

Suppose a finite simple graph B has the following hereditary property:
for every W subset V(B) for which B[W] contains an edge, there is a
partition W = A disjoint-union D disjoint-union Z with A,D nonempty,
|Z| <= k, and exactly one edge between A and D.

Then every induced graph on n vertices has at most C*n edges,
where C = 2(k+1)^2+1. More precisely, for n >= k+1 it has at most
C*(n-k)-1 edges. Induct on n, using the hereditary property on each
subproblem. The claim is trivial for n <= k (use the complete graph)
and for an edgeless graph. Otherwise apply the partition. Set
a=|A|, b=|D|, z=|Z|, n1=a+z, n2=b+z; both n_i<n.
If n1,n2 >= k+1, sum the induction bounds for B[A union Z] and
B[D union Z], then add the single crossing edge. Double counting
the edges in Z can only increase this upper estimate. It is at most
C*(n1+n2-2k)-1 <= C*(n-k)-1.
If, say, n1<=k and n2>=k+1, the edges not accounted for by B[D union Z]
are at most a*z + a*(a-1)/2 + 1 <= (k+1)*a <= C*a. Add the induction
bound on n2=n-a. The symmetric case is identical. If both n_i<=k,
then n<=2k; the complete graph bound is at most k*(2k-1), which is
less than C-1, hence at most C*(n-k)-1 when n>=k+1.
This proves the bound including k=0 (only the first case can arise).

## 2. Simultaneous peeling for arbitrary cardinality

For current family F, call face T=xyz removable at centre x if there
is a set Z of at most k(x) vertices of its link excluding y,z, such
that y and z are disconnected in (L_x(F)-yz)-Z. Equivalently yz is a
bridge of L_x(F)-Z. This includes the earlier small edge cut criterion
with bound k(x)+1: from a cut separating y,z, delete one endpoint
other than y,z of every other crossing edge. There is such an endpoint
since the graph is simple and the crossing edge yz is unique.

Delete all faces removable at any centre, or having an edge in a
nonempty finite book. At limit ordinals intersect. Survival is
monotone under enlarging the family: a path avoiding any prescribed
separator and the edge remains a path in a larger link; finite sets
of new vertices in the separator can be ignored when restricting to
an old link. Infinite books stay infinite. Thus the decreasing
process stabilizes set-sized at the greatest stationary subfamily.

Each deleted face is tagged at its first deletion with exactly one
responsible centre or edge and its deletion ordinal. At a responsible
edge all its finite book disappears at the first such stage, hence
only finitely many tags can be assigned there. Let d'(e) be their
number. For fixed x let B_x be the graph of x-tagged link edges.
For a finite W inducing at least one edge in B_x, take an edge whose
deletion ordinal is earliest among those edges, with any tie broken
arbitrarily. All edges of B_x[W] still existed immediately before
this deletion. A witnessing separator Z and the components after
removing Z and the chosen edge give a partition into two sides with
the chosen edge the only crossing edge. Restrict to W, assigning any
vertices absent at that stage arbitrarily to the sides: they are
isolated in B_x[W]. The separator still has size <= k(x) and the
two endpoints are on different sides. Section 1 gives a hereditary
density bound C_x*|W|, with C_x=2(k(x)+1)^2+1.

As in the endpoint-overlap splitting lemma of AllCentreLinkCuts.md,
make a conflict graph on E(G): a centre-tagged triangle forces its
two incident edges different; an edge-tagged triangle forces its
tagged edge different from one of its other edges. Give edge xy
the integer label n=C_x+C_y+d'(xy). For any finite set of edges of
common label n the conflict graph induced on that set has at most
n times its vertex count edges: charge x-conflicts by C_x per
incident edge, and edge-conflicts by d'(e) per responsible edge.
Every induced subgraph obeys the same estimate. Greedy degeneracy
and finite colouring compactness give a (2n+1)-colouring of this
label class. The countable union of these finite palettes splits
all deleted faces. Combining its colour with any splitter of the
stationary family gives a splitter of S. The converse is restriction.
Consequently the new stronger peeling is an exact countable
splittability equivalence for every triangle constraint family and
every finite threshold function k, without any bound on |V(G)|.

## 3. Finite simultaneous obstruction with prescribed book sizes

For finite subfamilies, replace finite-book deletion by deletion when
some represented edge e has book size <= d(e). If every finite
subfamily can be peeled to empty by this rule and the separator
rule, each has tags as above with at most d(e) faces tagged to e
and density C_x*|W| in every tagged link at x.

For each face the allowable tag choices are its three edges and
three vertices. Compactness of the product of these finite discrete
sets gives a single tag assignment for all of S. Indeed any
violation of a book-tag bound or of a finite link density bound
is witnessed by finitely many tagged faces, and every finite set
of faces has a satisfying assignment by hypothesis. The same
endpoint-overlap argument gives a countable splitter.
Contrapositively, nonsplittable S contains a finite nonempty
subfamily that peels to a nonempty stationary family A, in which

* every represented edge e has more than d(e) incident faces;
* for each face xyz and each of its vertices x, the endpoints y,z
  of the opposite link edge stay connected in L_x(A)-yz after
  deleting any <= k(x) other vertices.

Equivalently, by finite vertex Menger applied to the nonadjacent
vertices in L_x(A)-yz, there are at least k(x)+1 internally
vertex-disjoint alternate paths between y,z. In a K4-free graph the
links are triangle-free, so these alternate paths have length at
least three. The conclusion is stronger than merely large local
edge connectivity; paths cannot all pass through a small set of
shared internal vertices.

If G is a hypothetical witness for Erdős 595, each countable edge
colouring has a nonsplittable colour graph J, since otherwise pairing
the original colour with a splitter of its colour graph would split
G. Applying the conclusion to all triangles of this SAME J gives
the finite simultaneous configuration for arbitrary k and d. As
before, the configurations can be packed in continuum-successor
many pairwise vertex-disjoint copies: at each stage <= continuum
vertices were removed, the edges inside that set have a countable
bipartite cover via distinct binary real codes, and the crossing
edges are bipartite. Hence the remaining colour graph is still
nonsplittable. This is a necessary condition, not sufficient.

## 4. Strictness of the new core over intrinsic finite edge cuts

Let A0,A1,B0,B1 be pairwise disjoint infinite sets, add one vertex
s, and form the bipartite H with left side A0 union A1 union {s}
and right side B0 union B1. Its edges are the two complete bipartite
blocks (Ai union {s}) x Bi, i=0,1, and one additional edge uv with
u in A0 and v in B1. Let G join H to an infinite independent
set C, with all edges between C and H. This is tripartite, hence
K4-free and countably coverable, and its faces are exactly cxy
for c in C and xy in E(H).

Every edge is in an infinite book. At c the link is H; at a
vertex h of H it is complete bipartite between C and N_H(h), both
infinite. No finite edge cut of H crosses any edge: each infinite
complete bipartite block cannot have a nonempty finite cut, since
opposite-side endpoints have infinitely many edge-disjoint paths
(using fresh internal vertices). Thus in a finite cut the vertices
of each block must be on the same side, and their shared vertex
s forces both blocks onto that side, so even uv cannot cross.
All intrinsic finite-edge-cut peeling thresholds therefore leave
all faces. But in H-uv-{s}, u and v are disconnected. The new
vertex-separator rule with k(c)>=1 deletes every face cuv at the
first stage. In fact the remaining two blocks are stable for all
finite separator and infinite-book tests: in each surviving
infinite complete bipartite link block the endpoints of each edge
have arbitrarily many internally vertex-disjoint alternate paths,
and at h the remaining link is still infinite complete bipartite.
This supplies a strict core refinement even inside K4-free graphs.

## 5. Verification boundary

The elementary induction, compactness, and finite Menger consequence
are written mathematics. No independent review or kernel check of
this module yet. The argument does not remove the countably-many
order-restricted links gap and does not give an uncountably Ramsey
K4-free graph or rule one out. No publication or credit is claimed.
