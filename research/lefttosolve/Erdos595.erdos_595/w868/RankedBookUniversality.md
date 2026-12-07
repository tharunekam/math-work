# Exact derivative ranks by well-founded monochromatic book expansions

Written ZFC supporting theorem, 2026-12-07. Not a Lean receipt and not a solution
of the original existence question. Uses the already established
triangle-multiplicity derivative and triangle-cycle criterion; it does not
assume positivity of the derivative at an uncountable stage.

## 1. The rooted test graphs

Let kappa be any infinite cardinal. For an ordinal alpha with |alpha| <= kappa
define a rooted graph B(alpha,kappa) by starting from one edge of rank alpha.
For each edge of rank gamma, for each beta < gamma, attach kappa new private
vertices to the endpoints of that edge, making two new edges of rank beta for
each new vertex. Perform this rule for all new edges. Only the prescribed
adjacencies are included. All new vertices are distinct. The initial edge is
the root. Thus ranks decrease strictly along parent-child edge chains.
Every vertex has a finite chain of ancestors (the construction is by finite
generations). The entire graph has at most kappa vertices: each generation has
at most kappa vertices and there are countably many generations. The graph
is 3-colourable, by giving each new vertex the third colour relative to its
two already coloured adjacent endpoints. In particular it is K4-free.

A root edge of rank gamma in such a construction supports a copy of
B(beta,kappa) for every beta <= gamma: retain the root and only its groups
indexed below beta, and all descendants of those groups. Copies are ordinary
subgraph copies, not induced copies.

For a graph G define G_0=G, G_(gamma+1) by retaining an edge of G_gamma
exactly when it has at least kappa common neighbours in G_gamma, and
G_delta=intersection_(gamma<delta) G_gamma at limits. Vertex sets are fixed.

**Exact theorem.** For every alpha with |alpha| <= kappa, every edge xy of G
survives in G_alpha if and only if B(alpha,kappa) has an injective
edge-preserving embedding into G taking the root to xy. More generally if F
is any fixed graph on fewer than kappa vertices with every edge in G_alpha,
its inclusion extends to an embedding into G of the graph obtained by
attaching a fresh B(alpha,kappa) along every edge of F (identifying its root).
The new vertices can avoid any prescribed set A of fewer than kappa vertices
disjoint from F. No assertion of inducedness is made.

Proof of the forward assertion (including the generalization). Give every
base edge rank alpha. All base vertices are initially embedded, and all base
edges lie in G_alpha. Maintain the invariant that an edge of prescribed rank
gamma is mapped to an edge in G_gamma. Consider a request for a new tip on
an edge of rank gamma, in the group beta < gamma. Its already embedded
parent edge lies in G_(beta+1) by monotonicity. Consequently at least kappa
vertices in G_beta are common neighbours of its endpoints. Choose a fresh
one avoiding the forbidden set, all embedded base vertices and all
previously embedded tips. The two new edges now lie in G_beta as required.

To justify the scheduling, the total set of requests has size at most
kappa (also when F is infinite of size < kappa). Enumerate it in order type
at most the initial ordinal kappa. Before processing a request, process
its unprocessed ancestors in their finite parent order. At step xi < kappa
only finitely many additional requests are processed; the total number
processed before and during that step is < kappa (bounded by
max(aleph_0,|xi|) for infinite xi, with the finite case separate).
Together with F and A this excludes fewer than kappa vertices. This is
valid even when kappa is singular. Hence every request can be met and all
are eventually met. The resulting map is injective and preserves every
prescribed edge.

For the reverse assertion, use transfinite induction on alpha, with the
same ambient graph G and arbitrary chosen embedding. For alpha=0 the
root is an edge of G. For each beta<alpha, the root supports an embedded
B(beta,kappa), and hence is in G_beta by induction. Each of the kappa
private tips in group beta has both child edges supporting embedded
B(beta,kappa) and consequently both child edges lie in G_beta. Distinct
tips remain distinct under the embedding. Thus the root belongs to
G_(beta+1). This for all beta<alpha gives membership of G_alpha, at
successors directly and at limits by intersection. This proves the exact
root test. In particular it does not confuse finite independent witnesses
at the different derivative ranks with a coherent embedding.

## 2. Simultaneous countable-ordinal monochromatic universality

Set c=2^aleph_0 and kappa=c^+. Call a graph positive if it has no countable
triangle-free edge cover. The existing triangle-multiplicity theorem
(triangle-multiplicity.md; TriangleDerivative.lean) proves that G_alpha is
positive for every countable alpha whenever G is positive, for this
choice of kappa.

For every countable edge colouring of a positive graph G there is ONE
monochromatic class J that is positive: otherwise flatten the countably
many safe countable covers of the individual classes. All J_alpha for
countable alpha are positive by the derivative theorem. A positive graph
remains positive after forbidding any set of at most c vertices: the
edges from that set to its complement form a bipartite graph, and the
edges within that set admit the first-difference countable bipartite
cover from distinct binary vertex codes. If the rest were coverable the
whole graph would be coverable. This argument also applies to each J_alpha
independently.

Consequently for any alpha<omega_1 and any such forbidden set, there is a
triangle in J_alpha outside the forbidden set. Moreover by the established
TriangleCycleCriterion (df2cc6e425919ec0dacaf21d1c7fe353c0344bdc,
supplemental receipt 5f0a04a5ca6cc39e89885b18bd0a80ca16a6d079) there is
a finite nonempty even-incidence family of triangles there, with all its
edges in J_alpha. Here "even-incidence" means each edge is in an even
number of the selected triangles; no surface or manifold claim is made.

We can realize kappa disjoint copies of the triangle-rooted expansion of
every countable rank, simultaneously in J, and also kappa disjoint
even-incidence finite cores of every countable rank with the corresponding
expansion attached on every core edge. The finite core shapes may vary.

There is a scheduling issue: an already completed expansion of size
kappa might exhaust all the available witnesses for the next core, so do
NOT greedily build a whole expansion before starting another. Instead
index the core requests by omega_1 times kappa times {triangle,cycle},
of cardinal kappa, and for every core pre-index a countable union of
generations of its possible descendant requests. To accommodate variable
finite cycle shapes, allow a separate root slot for each natural number
and skip slots outside the finite core actually selected. Each possible
tip is indexed by a finite path of choices (root slot, smaller ordinal,
tip index, child side). There are at most kappa requests in total. Well
order all these requests together in order type kappa. Process missing
finite ancestors first, including the core request; skip unused slots.
When processing a core choose its finite triangle or cycle in J_alpha
avoiding all vertices used so far, fewer than kappa. When processing a
tip use Section 1's invariant and choose a new common neighbour in J_beta.
All requests are eventually processed, and all copies and all their
vertices are disjoint except for their prescribed root identifications.
All edges lie in the SAME original colour class J. For fixed alpha the
rooted expansion supports every smaller rank.

Let U be the fixed disjoint union, over alpha<omega_1, of kappa copies
of the graph obtained by attaching B(alpha,kappa) along all three edges
of a triangle. U is K4-free, has cardinality kappa, is 3-colourable and
contains a triangle. We have proved the universe/cardinal-level
equivalence
    G -> (K3)^2_omega   iff   G -> (U)^2_omega
for ordinary monochromatic subgraph copies in every G (in particular
every K4-free G). The reverse direction just uses a triangle of U.
The additional even-incidence assertion is not needed for this equivalence,
but shows that entire finite cycle cores can carry rank-alpha expansions
in the same colour class.

## 3. Limits and remaining root obstruction

The exact rooted test is valid even at uncountable alpha with |alpha|<=kappa.
The Ramsey universality assertion only uses countable alpha, where the
positivity theorem is already available. It does NOT establish a single
edge surviving all countable stages, positivity at omega_1, or a
nonempty fixed point. It also does not build a positive G: U itself
has a finite bipartite edge cover by its 3-colouring. The actual remaining
question is whether a K4-free host forces this universal target (equivalently
a triangle) under every countable edge colouring. A possible next use
of the exact test is to show that a proposed forcing or support construction
must produce coherent large branching rooted expansions, rather than only
one-level books or disconnected finite-depth evidence.

Verification: complete written proof above; no Lean verification asserted.
