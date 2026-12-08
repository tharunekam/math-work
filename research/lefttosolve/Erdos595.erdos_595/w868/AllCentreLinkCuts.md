# Order-free all-centre link cuts, finite rank, and face peeling

Written ZFC supporting theorem, 2026-12-08. This bypasses the countable-order
palette-product gap in SimultaneousOrderedCores.md for the intrinsic
all-centre condition, not for the stronger restricted-link conditions of
every order. It neither constructs a witness nor proves the original root.

Let G be a simple graph, S a family of its distinct triangular faces.
A splitter is a colouring of E(G) by natural numbers avoiding a
monochromatic member of S. For each vertex x choose a positive finite
integer k(x), and for each edge e a nonnegative finite integer d(e).
For A subset S, let L_x(A) be the actual (not order-restricted) link:
its edge yz corresponds to the face xyz in A. We use only link vertices
incident to edges, except when discussing cuts, where adding isolated
vertices does not matter. For finite A write r_x(A) for the graphic
incidence rank of L_x(A), i.e. number of vertices minus number of
components (zero on the empty link). Write E(A) for the edges in A.

## 1. The endpoint-overlap splitting lemma

Suppose each face of S is assigned either to one of its vertices x,
or to one of its edges e. Assume that at each x the link graph of faces
assigned to x is the union of k(x) forests, and at each e at most
d(e) faces are assigned to e. Then S has a countable splitter.

In fact it is sufficient in the vertex case that for each finite
nonempty subset W of its link vertices the induced link graph of
x-assigned faces has at most k(x)(|W|-1) edges.

Proof. Make a simple conflict graph H whose vertices are the edges of
G. For a face xyz assigned to x, put the conflict xy--xz in H.
For a face assigned to e, put a conflict between e and any one of
the other two edges of that face. A proper colouring of H splits
every face of S. There is no order on G and no requirement that a
centre be the least or greatest vertex of its assigned faces.

For each edge e=xy put b(e)=k(x)+k(y)+d(e). First colour each
edge by the integer b(e). For a finite nonempty set F of edges
with a common b-label n, let F_x consist of the neighbours y
such that xy belongs to F. The number of x-centred conflicts in
F is at most k(x)|F_x|, using the assumed density bound (also
true when F_x is empty). Hence the number of vertex-centred
conflicts is at most

    sum_{e=xy in F} (k(x)+k(y)).

The number of edge-assigned conflicts in F is at most
sum_{e in F} d(e): each can be charged to its assigned edge in F,
even if duplicate conflict edges are counted only once. Thus
the entire finite induced conflict graph has at most n|F| edges.
The same inequality holds on every induced subgraph. Greedy
deletion of a vertex of degree at most 2n gives a (2n+1)-colouring
of every finite induced graph in that label class. Compactness
gives a proper (2n+1)-colouring of the infinite class. Combine the
label n and its finite proper colour. Their countable disjoint
union is a splitter of S. If all b(e) <= N uniformly then no
initial label is needed and 2N+1 colours suffice directly.

This endpoint-overlap count is the new ingredient: a graph-edge
variable is in just two vertex-centred link row spaces, regardless
of how many different centres the face assignment uses. Merely
combining a countable family of independently chosen splitters
would not establish the conclusion.

## 2. Exact finite generic rank without a vertex order

Define

    D(A) = |A| - sum_x k(x) r_x(A) - sum_{e in E(A)} d(e).

Use k(x) disjoint copies of the incidence row space of L_x(S)
for each x, and d(e) separate slot rows for each graph edge e.
For a triangle T, its candidate vectors are: in each of the
k(x) copies for each of its three vertices x, the oriented
link incidence vector of its opposite edge; and the slot
basis vectors of each of its three edges. Orient link edges
arbitrarily. Give each face-candidate pair a separate independent
variable and take the generic column equal to their linear
combination in the rational function field over any prime field.
All vectors have finite support. This is not a signed boundary
or a flat transport matrix.

For finite A, the span of all its candidates has dimension
sum_x k(x) r_x(A) + sum_{e in E(A)} d(e), by disjointness of
the summands and the incidence rank formula. The independent
representative lemma and dummy-vector argument in
OrderedLinkForestDefect.md give exactly

    rank(A) = |A| - max_{B subset A} D(B).

Indeed independent representatives in the incidence summands
are forests in each copy, and independent slot representatives
use distinct slots. Expanding a nonzero representative minor
multilinearly gives a nonzero generic minor: the monomial
identifies every face-candidate choice and so has that
determinant as its coefficient. Conversely every B gives the
candidate-span upper bound on rank. This is valid in every
characteristic.

If all finite B have D(B)<=0, each finite subfamily has such
a forest-and-slot assignment. There are finitely many
candidate choices per face even though the total vertex set
can be arbitrarily large. Finite product compactness yields
one global assignment, since repeated slots and finite cycles
are finite forbidden configurations. Section 1 now gives a
countable splitter.

Consequently a nonsplittable S has a finite inclusion-minimal
deficient subfamily A. Each represented edge e belongs to more
than d(e) faces of A: otherwise delete its entire book of m<=d(e)
faces. The slot term drops by at least d(e), while every rank
term is nonincreasing. Thus D cannot decrease, contradicting
minimality (the empty family has defect zero).

For every x and every cut of L_x(A) with m>0 crossing edges,
we have m>k(x). Indeed, if m<=k(x), remove exactly the m faces
at x corresponding to the crossing link edges. The link
incidence rank at x drops by at least one, since some previously
connected vertices are now separated. For this argument keep
the original finite link vertex set, counting vertices which
become isolated; doing so does not change incidence rank.
All other rank and slot terms are nonincreasing. The defect
cannot decrease, again contradicting minimality. In particular
each link component with edges is (k(x)+1)-edge-connected, in
the sense of nontrivial cuts, and every face lies in a finite
cycle at ALL THREE vertices. This property is intrinsic, not
merely a pair of order-restricted conditions. In a K4-free
graph these cycles have length at least four.

In a hypothetical witness G, any countable edge colouring
has a nonsplittable colour graph J (otherwise combine the
countably many countable refinements). In that SAME J all
finite threshold assignments k and d above are possible.
The finite deficient families may be chosen in continuum-
successor many vertex-disjoint copies by deleting at most
continuum vertices at a time: edges within the deleted set
have a countable bipartite cover by first differing binary
real codes, and crossing edges are bipartite. This gives
simultaneously arbitrarily high link edge connectivity and
book size on one finite monochromatic family, not an infinite
construction. At a least-cardinality witness one can instead
pack as many as its vertex cardinal, using minimality.

The small-kernel argument extends as well: a generic column
basis omits exactly as many faces as the kernel dimension
(by the finite basis expansions of omitted columns).
Basis faces have a splitter by the rank and compactness
argument. Charge one arbitrary incident edge per omitted face.
The full graph is countably coverable iff the charged-edge
graph is, using disjoint palettes on that graph and its
complement. In particular kernel dimension at most continuum
rules out a witness.

## 3. Exact simultaneous transfinite intrinsic cut peeling

Fix k as above. Starting from any S, delete at each successor
stage all faces T satisfying at least one of these conditions
in the current family A:

* some edge of T belongs to a finite book in A;
* for some vertex x of T, the opposite link edge lies in a
  nonempty cut of L_x(A) of size at most k(x).

At limit ordinals intersect. The surviving property is
monotone under enlarging A: an infinite book stays infinite,
and every cut separating endpoints of a given link edge has
at least as many crossing edges after enlargement (restrict
the cut to the previous vertex set). Stabilization is
set-sized, and the stationary family C is the greatest
subfamily of S satisfying all book and cut requirements.

Here is the simultaneous removal proof. At its first
deletion each face gets a single responsible edge (finite
book) or responsible vertex (small cut), and its deletion
ordinal. For an edge e, at the first stage at which its
book is nonempty and finite, every member disappears.
Consequently finitely many faces are tagged with e; set d(e)
to this number.

For a fixed x, let B_x be the link graph of x-tagged faces.
For every finite nonempty set W of its link vertices,
the number of edges of B_x[W] is at most k(x)(|W|-1).
Prove this by induction on |W|. If the induced graph has no
edges, the result is immediate. Otherwise pick a tagged
face of earliest deletion ordinal among its edges. The cut
witnessing that face's deletion, restricted to W, has two
nonempty sides, as the chosen edge crosses it. Every edge
of B_x[W] was present at the chosen ordinal (including
ties), so at most k(x) of these edges cross the cut.
Apply induction on each side, then add the crossing
edges: k(x)(|W_1|-1)+k(x)(|W_2|-1)+k(x)
= k(x)(|W|-1). Any vertices not in the original link
can be put on either side; no tagged edge is affected.

Section 1 therefore gives ONE countable splitter of every
deleted face, independent of the ordinal length of peeling.
Taking its pair with a splitter of C proves

    S is countably splittable iff C is countably splittable.

This conclusion holds for arbitrary finite k(x) simultaneously
at all centres, even when the k(x) are unbounded. It also
works for arbitrary triangle constraint families, not just
all triangles of an induced edge graph. A stationary family
need not be the full triangle set of its underlying edges.

For k(x)=1 this answers the intrinsic all-centre target
of SimultaneousOrderedCores.md without any cardinal bound
on V or countable collection of orders. It does NOT show
that simultaneous peeling in countably many *restricted*
ordered links preserves nonsplittability: a restricted
link cut need not be a cut of the full link, and the
endpoint-overlap count would acquire additional copies.

For strictness against ordinary book peeling, start with
one triangle and recursively attach countably many private
tips to every existing edge, with no other new edges.
The resulting K4-free graph has every edge in an infinite
book. Each link is a tree: at birth a tip's link is its
parent edge, while attachment along an edge incident to
an existing vertex adds a leaf to its link. Every finite
link cycle would appear at a finite generation, where
leaf attachment cannot create it. Thus intrinsic k=1
peeling deletes all faces at once. Conversely a complete
tripartite graph with three infinite parts is a fixed
point for every finite k(x): its nonempty link is complete
bipartite with both sides infinite, and any cut crossing
one edge crosses infinitely many edges (if finitely many,
remove their finitely many endpoints and use fresh
vertices on both parts to connect the original endpoints
by a path avoiding the cut edges). Every book is infinite.
Yet it has a finite triangle-free edge cover, by its
three-part colouring. Nonempty or even robust fixed
points alone do not imply the original.

## 4. Verification boundary

Written proof using finite graph density, linear algebra,
compactness and transfinite induction. No Lean compiler
execution or independent reviewer in this session. The
previous finite-order proof is not changed. This result
bypasses its intrinsic all-centre gap only; the positive
ZFC existence of one K4-free nonsplittable graph, or
a disproof, remains open.
