# Critical-edge witness fans: exact rank and edge-criticality

W121 generation 35. Auxiliary finite theorem, not the Erdős 165 root.

Let G be triangle-free with independence number a. Let uv be a critical edge
and T an independent exterior witness of size a-1, anticomplete to u and v.
Put W=V(G) minus (T union {u,v}). Every w in W has a nonempty T-support:
otherwise T union {w} and one of u,v is independent of size a+1, because w
cannot be adjacent to both endpoints of an edge.

For each t in T let P_t consist of vertices of W with T-support exactly {t}.
P_t is independent (common neighbor t). Replacing t in T by P_t shows
|P_t|<=2. If |P_t|=2, write its two vertices x_t,y_t. They must collectively
meet both endpoint neighborhoods, since otherwise one endpoint can also be
inserted into the replacement, giving size a+1. By triangle-freeness the
two vertices have exactly opposite endpoint labels, say ux_t,vy_t are edges,
and uy_t,vx_t are nonedges. No double slot has an unlabelled vertex.

Let D={t: |P_t|=2}, r=|D|. For distinct i,j in D, at least one of x_i y_j
and x_j y_i must be an edge. Indeed, if neither is an edge, the four
vertices are independent: same-label pairs share u or v and hence are
nonadjacent, and each within-slot pair shares its slot t. They can then
replace i,j in T, gaining two and exceeding a. Thus the cross-incidence
digraph A on D defined by i->j iff x_i y_j is an edge is semicomplete.
In particular there are at least r(r-1)/2 cross edges. This is strictly
stronger than the separate endpoint Hall conditions: with two slots and
no cross edges the two endpoint neighborhoods each match bijectively to
the slots, but rank is four rather than three.

## Exact converse and edge-critical classification

For any r>=0 and loopless digraph A on r slots, form the graph F(A) with
vertices u,v,t_i,x_i,y_i. Its complete edge list is uv, ux_i, vy_i,
t_i x_i, t_i y_i and x_i y_j for arcs i->j. There are no other edges.
It is triangle-free for every A: each t_i has nonadjacent neighbors,
u and v have independent neighborhoods, and all remaining edges form
a bipartite x-y graph.

The rank of F(A) is r+1 iff A is semicomplete. The set of all t_i plus u
gives the lower bound. If some distinct pair has no arc in either
direction, take all other t_i and both x,y pairs, yielding r+2.
Conversely each independent set containing an endpoint contains no full
double slot and therefore has at most r+1 vertices. A set without an
endpoint can gain one over the one-per-slot budget only by taking both
x_i,y_i in a slot; it cannot take two full double slots when A is
semicomplete. This proves the exact criterion including r=0.

Under semicompleteness all five types of non-cross edges are critical:
* delete uv: take all t_i and u,v;
* delete ux_i: take u,x_i,y_i and all other t_j;
* delete vy_i: take v,x_i,y_i and all other t_j;
* delete t_i x_i: take v,t_i,x_i and all other t_j;
* delete t_i y_i: take u,t_i,y_i and all other t_j.
Every displayed set has r+2 vertices and is independent after exactly
the specified deletion. For a cross edge x_i y_j, if the reverse arc
is absent then deleting the edge admits both full slots i,j and all
other t_k, again r+2. If the reverse arc is present, deleting the edge
leaves semicompleteness and therefore does not increase rank.
Consequently F(A) is edge-critical at rank r+1 iff A is a tournament
(exactly one arc for each unordered pair). Every semicomplete fan
admits a rank-preserving edge thinning to such a tournament fan.

In the ambient graph G, the induced graph on u,v and the double slots
is exactly F(A): support definitions exclude all unwanted t-x or t-y
edges, triangle-freeness excludes same-label and within-slot edges,
and all remaining incidences were specified. Its rank is r+1.
It is not valid to conclude ambient noncriticality from noncriticality
inside the induced fan: exterior witnesses may use vertices outside it.
The full fan classification is not a claim that r must be large in an
extremal graph.

## General disjoint gain-one blocks

More generally, let B_i be pairwise disjoint subsets of T and X_i
pairwise disjoint independent subsets of W, with every T-support of
X_i contained in B_i and |X_i|=|B_i|+1. Each X_i must meet both endpoint
neighborhoods, and every pair X_i,X_j must have a cross edge: otherwise
replace B_i union B_j by X_i union X_j, gaining two. For any subfamily
J, every independent subset I of the union of its X_i satisfies
|I|<=sum_{i in J}|B_i|+1 by replacement. Equivalently the minimum
vertex-cover number of that induced graph is at least |J|-1.
This provides a packing obstruction for disjoint tight Hall-deficit
blocks, not an asymptotic Ramsey bound. The singleton fan is its
exact rank and critical-edge model.

The standalone Lean candidate checks the replacement slack inequality,
the disjoint-gain contradiction, and the abstract finite slot capacity
bound. The graph-level equivalences and edge-critical witnesses above
are direct mathematical proofs, not claimed as kernel-checked until
the corresponding exact formalization is compiled. Independent finite
audits test graph ranks and every edge deletion separately.

## Exact arbitrary-conflict rank and near-maximum block packing

The semicomplete criterion is a specialization of the full rank formula.
For a loopless digraph A let B be its simple undirected conflict graph,
with ij an edge precisely when at least one of i->j,j->i is present.
Then

    alpha(F(A)) = r + max(1, alpha(B)).

An independent set without endpoints has at most one vertex per slot
plus one per full double slot; the full double slots are independent
in B. Conversely, any independent D in B lifts to both x_i,y_i for
i in D and t_i for i outside D, of size r+|D|. The endpoint-containing
sets have size at most r+1, attained by all t_i together with u.
This also handles the empty conflict graph on zero slots. Thus even
nonsymmetric choices of arcs realizing a given B have the same rank.

In an ambient triangle-free graph of rank a, let T be an independent
set of size a-s, with s>=0, not necessarily a critical-edge witness.
For pairwise disjoint blocks B_i in T and pairwise disjoint independent
sets X_i outside T, assume every T-neighbor of X_i lies in B_i. Put
g_i=|X_i|-|B_i|>=1. Define a conflict graph H on the indices with edge
ij iff some edge joins X_i and X_j in G. Every independent set J of H
lifts to (T minus union_{i in J} B_i) union union_{i in J} X_i, of size
|T|+sum_{i in J}g_i. Hence the weighted independence rank of H is at
most s, without any assumptions on triangles of H. In particular,
alpha(H)<=s and, when r>0 and s>0, by the elementary Caro-Wei bound

    e(H) >= r(r-s)/(2s).

For completeness, a random ordering of H selects all vertices preceding
their neighbors; these vertices are independent and the expected count
is sum_i 1/(deg_H(i)+1). Cauchy-Schwarz bounds this expectation below by
r^2/(2e(H)+r); comparison with s gives the displayed result. Distinct
conflict edges require distinct edges between the disjoint X_i, so at
least this many original edges lie between the blocks. More exactly
one may use the Turan bound on the complement of H. The weighted
constraint contains more information than the unweighted count.

In the special paired-slot construction, the full formula shows that
arbitrary conflict graphs H of rank at most s can occur, even when the
ambient graph is triangle-free: orient each edge of H once to form A,
then alpha(F(A))=r+max(1,alpha(H)). Thus triangle-freeness alone cannot
impose triangle-freeness on the conflict graph or force a stronger
universal rank budget. This is a precise obstruction to repeating
a Ramsey bound directly on the gain-one conflict graph. The new
inequalities concern auxiliary rank and do not determine the original
asymptotic equivalent.

## Exact residual after deleting the unused witness neighborhood

There is a stronger ambient conclusion that does not follow from merely
counting cross edges. Let D be all double slots in the exterior witness T
of the critical edge uv, and put S=T minus D. Write F for the induced fan
on u,v and the 3r double-slot vertices. Then

    G - N[S] = F.

The fan is anticomplete to S, by the support and exterior definitions.
For the other inclusion, suppose z is outside F and S and anticomplete
to S. Since uv is an edge, z is nonadjacent to at least one endpoint.
If that endpoint is u, choose u and, in every double slot i, choose
one of t_i,y_i nonadjacent to z: these two vertices are adjacent, so
triangle-freeness prevents z from being adjacent to both. These
choices are independent across slots because all y_i share v, the
t_i are mutually nonadjacent, and y_i has no T-neighbor except t_i.
They are also anticomplete to S. Together with S and z this is an
independent set of size |S|+r+2=a+1, a contradiction. If the endpoint
is v, use t_i,x_i instead. Thus every outside vertex has a neighbor
in S, as claimed.

In particular a full double-slot fan (S empty) must be the entire
ambient graph, and cannot admit even one extra vertex in a triangle-free
rank-preserving extension. For an edge-minimal graph this additionally
forces its conflict digraph to be a tournament. In all cases

    n <= 3r+2 + (a-1-r)(a+1),

because G is the disjoint union of F and N[S], each closed
neighborhood has at most a+1 vertices. More precisely the remaining
rank after deleting N[S] is exactly r+1, and the residual has precisely
3r+2 vertices. For a Ramsey-scale family with n>=c a^2/log(a), the
number a-1-r of unused witness vertices is at least
(n-3a+1)/(a-2) for a>2, hence at least (c-o(1)) a/log(a).
These are constraints on all exterior witnesses of every critical
edge. The residual fan conclusion is exact, not a coefficient
improvement. It does not force a large double-slot count.

The second independent audit found no rank-preserving extensions of a
full fan with an added exterior vertex nonadjacent to both endpoints.
The proof above explains that observation and strengthens it to all
triangle-free extensions, including those adjacent to an endpoint.
