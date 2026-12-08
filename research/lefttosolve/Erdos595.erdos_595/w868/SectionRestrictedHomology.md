# Section-restricted homology and bounded incoming transport spans

Written ZFC supporting theorem, 2026-12-08. This combines the finite-density
criterion of IntegralCycleExpansion.md §3 with a restriction of the twisted
chain map from TwistedHomologyCoverDescent.md. Unlike FolnerCoverHomology.md,
no amenability, approximate invariance, or finite-dimensional invariant
subspace is assumed. It is not a construction of the infinite original.

## The section and its restricted boundary

Let G be a simple graph with a fixed total vertex order, K a field, and
mu an infinite cardinal. Give each vertex x a nonzero K-vector space L_x,
possibly of arbitrary dimension. Let t_xy:L_x→L_y be invertible linear
transport along an oriented edge, with inverse t_yx and flatness
t_yz t_xy=t_xz on triangles. All direct sums below are algebraic, with
finite support. Choose one nonzero vector s_x in each L_x. Assume:

(S) At every vertex y, the span of s_y and all t_xy(s_x) for edges x<y
has dimension at most mu.

Only the chosen sections, not the full coefficient spaces or the
monodromy orbit of a chosen vector, enter (S). In particular arbitrary
local systems of dimension at most mu satisfy it, even if the field is
larger than 2^mu and the holonomy group is nonamenable.

For each ordered triangle x<y<z choose the single face coefficient s_x.
Define a map B from the free K-vector space on base triangles to the direct
sum of L_x over increasing edges xy by sending that triangle to the vector
with coefficients s_x at xy, -s_x at xz, and t_xy(s_x) at yz. It is the
full twisted d_2 composed with the injective map assigning to each face its
one-dimensional coefficient line. Consequently Z_s=ker B is a subspace of
the full twisted top cycle space, under that injection. In a K4-free
graph the latter is H_2 of the flag complex with these local coefficients.
Injectivity of B is strictly a test on the selected face lines, not an
assertion that all twisted cycles vanish.

## Density and an infinite palette

Choose at every vertex y a basis of the span in (S) containing s_y.
Index it injectively by mu with s_y at index 0, using the same index set
at every vertex (some indices may be unused at a given vertex). Give an
increasing edge xy the finite support S(xy) of t_xy(s_x) in that basis
at y. The set of all finite subsets of mu has cardinal mu.

Suppose B is injective. Fix one edge colour S, a finite subset of mu,
and any finite nonempty family A of triangles all three of whose edges
have that colour. Let E(A) be the union of their edges. For each edge
uv in E(A), u<v, every coefficient of B on these faces lies in the
subspace of L_u spanned by its basis entries indexed in S union {0}
(ignore unused indices). Indeed the first two edges of a face x<y<z
have coefficients ±s_x. The remaining edge yz has coefficient
t_xy(s_x), with support S at y. This is the reason for choosing the
increasing orientation consistently.

The target dimension on this finite family is at most
D|E(A)|, where D=|S union {0}| is a positive integer. By injectivity,
|A|≤D|E(A)|. This holds for every finite family in that colour class.
The finite-density splitter of IntegralCycleExpansion.md §3 therefore
gives a safe (2D+1)-colouring of the edge graph of colour S. To recall
its proof, assign each triangle in a finite family a representative
incident edge using Hall with D copies of each edge. Join its
representative to one other incident edge in an auxiliary conflict
graph; the resulting graph has an orientation of outdegree at most D
(after retaining one arrow per undirected conflict edge). Every induced
finite subgraph has a vertex of degree at most 2D, hence has a proper
(2D+1)-colouring. Compactness gives one such splitter for all triangles
in the colour class. This argument uses only the finite-density bound,
not the strict Hall inequality.

Combining the original finite-support label with its finite refinement
uses at most mu colours, since mu is infinite. Thus injectivity on the
one-dimensional section-selected face lines suffices for a mu-colour
triangle-free edge cover.

The reasoning is unchanged for a restriction to any edge subgraph:
retain the sections, bases and labels, and restrict B to its remaining
triangles. In particular no extension or re-selection of sections is
needed when passing to an edge subgraph. Nor is there any use of
d_1 d_2=0 in the density estimate; flatness is used to identify the
map as a genuine topological boundary, not for this combinatorial
sufficiency.

## Arbitrary face charges, small selected kernel

Let h=dim_K Z_s, as a cardinal. Choose a set P of base triangles of
cardinality at most h such that any member of Z_s vanishing on P is zero.
For infinite h, use the union of the finite supports of a basis of Z_s.
For finite h, repeatedly choose a coordinate nonzero on a vector of
the remaining common-vanishing subspace. Each choice lowers the
dimension by at least one, so at most h choices are required. If h=0
choose the empty set.

For EVERY assignment of one incident base edge to each face in P, let
R be the set of assigned edges. All triangles of G minus R avoid P.
A selected cycle there would extend by zero to an element of Z_s
vanishing on P, hence be zero. The preceding theorem gives a mu-colour
safe cover of G minus R. Therefore G is mu-coverable iff the graph on
R is, for every choice of charges (restriction and disjoint palettes).

If h≤2^mu, the charged graph has at most 2^mu nonisolated vertices.
Inject these vertices into binary sequences indexed by the initial
ordinal mu. Colour each edge by the least differing coordinate; each
class is bipartite. Adding this mu-colour cover to the preceding one
proves mu-coverability of G. This also applies if a small face set P
meeting every nonzero selected cycle is given directly, without a
bound on the dimension of the entire twisted kernel.

For a hypothetical least-cardinality K4-free graph not countably
triangle-coverable, of vertex cardinal kappa, every system and section
satisfying (S) for mu=aleph0 has dim Z_s=kappa. The upper bound holds
because the domain has at most kappa triangles; if the lower bound
failed, the charged graph would have fewer than kappa nonisolated
vertices and would itself be a smaller K4-free witness. More generally
every face set detecting all selected cycles must have size at least
kappa. This is a conclusion about a scalar coordinate per base face,
even if the full twisted coefficient space is enormous.

## Cover interpretation and exact criterion

For a triangle-flat graph covering choose one lift s_x of each base
vertex and take L_x to be the free vector space on that fiber, with
permutation transports. Condition (S) says that at most mu distinct
lifts at y are reached by transporting the chosen lifts along all
incoming edges x<y (including the chosen lift at y). Only the
selected lifted triangle from s_x at its least vertex is allowed in
Z_s. Therefore even when the whole cover has huge H_2, a small kernel
on this selected family certifies coverability downstairs. In
particular the criterion is applicable to arbitrary countable-sheet
covers without any Følner assumption. For these countable-sheet
covers, coverability descent itself was already established in
FlatCocycleDescent.md; the new point is the restricted top-cycle test,
and its formulation for arbitrary local systems satisfying (S).

For any mu-edge-colouring, if every monochromatic edge graph admits
some system/section satisfying (S) with selected cycle kernel of
dimension at most 2^mu, it has a mu-colour safe refinement. Flatten
these refinements to one mu-colour cover. Conversely a safe colouring
has no monochromatic triangles, so the trivial rank-one systems
already have zero selected kernel. Thus this is an equivalent
coverability criterion, permitting different fields and sections
on different colours. For a noncoverable graph, some monochromatic
class is itself noncoverable and must defeat EVERY such section
test simultaneously.

## Strictness: a connected host with arbitrarily large full H_2

Let lambda be any infinite cardinal above the continuum. Take lambda
copies of the octahedron graph K_{2,2,2}, identifying one vertex in
each copy to a single common vertex v, with no other identifications
or edges. The graph is connected and K4-free. Each octahedron flag
complex is a triangulated 2-sphere. Every triangle is in one copy and
every edge is in exactly one copy, so the top boundary is a direct
sum of the octahedral boundary maps.

Use the trivial rank-two system K², order v before every other vertex,
and choose s_v=(1,0) and s_x=(0,1) for every other vertex. Condition
(S) holds with incoming span of dimension at most two.

In an individual octahedral sphere, any vector-coefficient top cycle
has the form of its coherent oriented fundamental cycle times one
common vector w in K². Indeed each edge lies in exactly two faces
with opposite induced orientations, and the adjacency graph of faces
through edges is connected, so the boundary equations equate all
coherently oriented face coefficients. This works in every field.
The sphere contains faces through v and faces avoiding v. A selected
cycle must therefore have w simultaneously in K(1,0) and K(0,1),
forcing w=0. Since the edge and face domains are direct sums over
copies, Z_s=0 for the entire connected graph.

By contrast the full twisted H_2 of this very system has dimension
lambda (two dimensions per sphere). Indeed for ANY nonzero
finite-rank flat local system, restriction to a sphere trivializes
because its flag complex is simply connected; each copy contributes
a nonzero fundamental top cycle with coefficients in that system.
No edge is shared between copies, so these cycles are independent.
In particular the earlier small full-twisted-homology test cannot
certify this graph using any nonzero finite-rank local system.
The selected-cycle test does certify it. The graph is of course
already finitely vertex-colourable (choose a common part containing v
in every octahedron), so this is a strictness example for the
homological certificate, not a candidate Ramsey host.

Limitations: this does not show that an arbitrary graph admits a
section with small selected kernel. It neither constructs a ZFC
witness nor proves nonexistence. The ordinary finite-rank, Følner
and countable-sheet descent results remain distinct. This is a
written proof, not a Lean verification receipt; independent review
and formalization remain pending.
