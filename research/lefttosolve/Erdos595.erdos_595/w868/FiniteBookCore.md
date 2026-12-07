# Arbitrary-ordinal finite-book peeling, with exact list extension

Written ZFC supporting theorem, December 7, 2026. This is not a solution
of the infinite existence problem or a Lean verification receipt. It
strengthens the finite-multiplicity case of triangle-multiplicity.md
and complements RankedBookUniversality.md: countable branching can be
made genuinely infinite-depth, with no bound on the ordinal of peeling.

## 1. A general finite-charge peeling theorem

Let G be a simple graph, E its edge set, and T the family of its
three-edge triangles. Let K be any surviving edge set. Suppose the
remaining edges E minus K have ordinal ranks r(e), and for each such e
let d(e) be the number of triangles t containing e in which every other
edge is either in K or has rank at least r(e). Assume d(e) is finite.
No restriction on the order type or cardinality of the rank range is
needed. Given any safe colouring of K, and any finite list L(e) of
at least d(e)+1 allowed colours on each removed edge, there is a safe
colouring of all of E extending the given colouring and respecting
every list. The colours may come from any set; safety means no
monochromatic triangle.

Proof. The product of the finite discrete nonempty lists is compact
in ZFC. Each triangle meeting E minus K imposes a clopen condition
on this product, treating the given colours of surviving edges as
constants. Triangles contained in K are already safe. To check the
finite intersection property, take finitely many triangle conditions
and let F be the finite set of their removed edges. Process F in
nonincreasing order of rank, with any tie-breaking. At the moment e
is coloured, look only at the selected triangles for which e is the
last removed edge to be coloured. Each such triangle has both its
other edges in K or at ranks at least r(e). There are at most d(e)
such triangles. Each forbids at most one colour (and none if the
other two colours differ). The list has at least one remaining
colour. After processing F all selected conditions hold. Assign
arbitrary list values outside F. Compactness gives a simultaneous
choice satisfying every triangle condition, proving the theorem.

This is a list-extension statement, not just a disjoint palette
argument. In particular if d(e)<=t uniformly, any safe colouring of
K by a palette of k>=t+1 colours extends without adding colours
or changing the colour of a single surviving edge. When d(e) varies
over the natural numbers, every safe countable colouring of K
extends using the same countable palette, by taking the first
d(e)+1 natural numbers as the lists. A finite palette of size k
can also be enlarged to max(k,t+1) in the uniform case.

## 2. Infinite-book fixed point and its finite-threshold analogues

For an edge set S define D_infty(S) to retain precisely the edges
belonging to infinitely many triangles all of whose edges are in S.
Iterate from E through all ordinals, intersecting at limits.
This decreasing sequence stabilizes at some ordinal below |E|^+
for infinite E (or after finitely many strict steps for finite E):
otherwise choose a different deleted edge at each strict successor
stage, contradicting cardinality. Denote its fixed point K_infty.
It is the greatest subset of E in which every edge belongs to
infinitely many internal triangles. Indeed, any such subset survives
each stage by induction and is therefore contained in K_infty.

For a removed edge e let r(e) be its unique removal stage, i.e.,
e lies in S_r(e) but not S_(r(e)+1). Every triangle charged to e
by Section 1 is a triangle in S_r(e), since its other edges are
survivors or removed no earlier. There are only finitely many
such triangles, by definition of D_infty. Section 1 applies.
Consequently any safe countable colouring of K_infty extends to
all of G without changing its values on the core. In particular
G is countably coverable iff K_infty is. If K_infty is empty,
the original graph is countably coverable regardless of how many
uncountable derivative stages were needed to empty it.

Likewise fix a nonnegative integer t and retain precisely those
edges with more than t internal triangles. For the eventual
fixed point K_t, the same proof has d(e)<=t. For every finite
k>=t+1, G admits a safe k-colouring iff K_t does, and any such
colouring of K_t extends. For countable palettes the same
equivalence holds at every ordinal stage, including the fixed
point. In each case the removed graph alone is coverable:
the list theorem can be applied to the subgraph of deleted edges,
using the same ranks (its charge counts can only decrease).
Thus the deleted edges are a member of the countable-cover ideal,
not just a graph that happens to be coverable jointly with the core.

The case of a finite charge per edge is essential to this argument.
A countably infinite set of forbidden colours could use the
entire palette. We make no claim that continuum-threshold peeling
preserves positivity at an uncountable stage.

## 3. A genuinely infinite-depth monochromatic target

Call a graph positive if every natural-number edge colouring has
a monochromatic triangle. For every countable edge colouring of
a positive graph, some colour class J is itself positive, since
otherwise its colour classes' countable covers could be flattened.
Its K_infty is positive by Section 2. In a K4-free host all these
subgraphs remain K4-free. This proves that the original existence
assertion is equivalent (universe by universe) to the same assertion
with the added requirement that EVERY edge has infinitely many
common neighbours within the witness itself.

Define W(F) for any finite simple graph F by repeatedly adjoining
countably infinitely many private common neighbours to every edge,
starting with F, and repeating the attachment on each newly created
edge at every finite generation. There are no other prescribed
edges. In contrast to the well-founded rank tests, this countable
graph has a nonterminating descendant tree: every edge lies in
infinitely many triangles. If F is K4-free, so is W(F); each new
vertex has precisely its two adjacent parents among vertices in
earlier generations, and new vertices in the same generation are
pairwise nonadjacent. A four-clique cannot have a latest vertex
outside the initial F. If F is 3-colourable then W(F) is too.

In a graph with infinite internal triangle multiplicity at every
edge, any finite embedded F extends to an injective ordinary
subgraph embedding of W(F). Enumerate its countable requests
and process the finite missing ancestry of each request first.
At every finite step only finitely many vertices have been used;
the two parent endpoints have infinitely many common neighbours,
so a fresh vertex can always be chosen. No inducedness is claimed.

Write c=2^aleph_0 and kappa=c^+. The same positive colour class J
contains kappa pairwise vertex-disjoint copies of W(K3) and
kappa copies of W(F) for finite nonempty even-incidence triangle
cores F (the shapes F may vary). To prove this, recurse for kappa
steps, interleaving the two kinds of request. Before each step
forbid all earlier vertices, at most c because every expansion is
countable. Deleting at most c vertices preserves positivity:
the crossing edges are bipartite, and the edges internal to the
forbidden vertices have the binary first-difference countable
cover. Apply Section 2 to the remaining positive graph, and pick
a triangle, or a finite nonempty even-incidence triangle family
using TriangleCycleCriterion. All its edges are in the new
positive infinite-book core. Embed W(F) there by the preceding
construction. Every copy lies in the SAME original colour class.
This recursion uses no assertion of continuum-sized branching.

Thus for every G, G arrows (K3)^2_omega iff G arrows (the disjoint
union of kappa copies of W(K3))^2_omega. The reverse is immediate
since the fixed target contains a triangle. The forward statement
has the additional cycle-core version above. This target has
cardinality kappa and is 3-colourable, so its own existence
does NOT solve the original.

## 4. Why this is not the earlier countable-rank test

For any alpha and infinite kappa with |alpha|<=kappa, the well-founded
B(alpha,kappa) of RankedBookUniversality.md can have very high
large-book rank. Nevertheless its infinite-book fixed point is empty.
If a nonempty edge subset had infinite internal multiplicity at each
edge, select an edge of minimal construction rank. Its only possible
triangles are the at most one parent triangle and its private child
triangles, the latter each requiring two edges of strictly smaller
rank. No such child triangle is present. This contradicts infinite
multiplicity. The classification of triangles follows by taking a
latest-generation vertex of a triangle: its other vertices must be
the two parents. At generation zero there is only the root edge.

So finite-charge transfinite peeling supplies a genuinely new
infinite-depth requirement, not an inference from existence of
arbitrarily high well-founded ranks. It is orthogonal to the
continuum-branching countable-rank requirement. The missing root
remains a K4-free positive graph in ZFC; nothing here constructs
one or proves positivity for the large-multiplicity fixed point.

Verification: complete written argument, finite-list compactness in
ZFC; no new compiler run or upstream filing. The finite cycle
consequence uses the previously supplemental-checked criterion,
whose ordinary pinned replay remains independently queued.
