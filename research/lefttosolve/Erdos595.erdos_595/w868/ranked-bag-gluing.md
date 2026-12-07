# Ranked bag gluing: an obstruction to tree-amalgamated Folkman constructions

This is a construction barrier for the original Erdős 595, not a solution to the root. It does not require (K_4)-freeness. It concerns arbitrary-size bags, arbitrary adhesion, and arbitrarily many branches.

## Ranked edge homes

Let (G) be a graph. Suppose its edges have a home map (h:E(G)→ P) into a partially ordered set with the following properties:

1. Each lower cone of (P) is a chain.
2. There is (r:P→ℕ) separating comparable distinct nodes.
3. The three homes of every triangle of (G) have a common upper bound in (P).
4. For each (p∈ P), the spanning subgraph consisting of edges with home (p) admits a countable triangle-free edge cover.

Then (G) itself admits a countable triangle-free edge cover.

**Proof.** For every home choose one such countable cover, and assign to each edge (e) an index (i(e)∈ℕ) of a covering subgraph in its home. Give (e) the colour ((r(h(e)),i(e))), a countable palette. In a monochromatic triangle the three homes lie below a common upper bound, so they are pairwise comparable. Equality of their ranks implies that they are all the same home. Equality of the second coordinates would then put all three edges in one triangle-free layer of that home, a contradiction. The proof also works if condition 3 is replaced directly by the requirement that the three homes of every triangle be pairwise comparable.

The abstract Lean implementation uses the exact upstream definition of a countable union of triangle-free graphs. Instead of choosing (i(e)), it uses the given cover layers and the natural-number pairing equivalence. Its assumptions only require each home edge to appear in some triangle-free layer assigned to that home; those layers can even contain unrelated edges. The resulting layers are intersected with (G).

## Ordinary tree decompositions, without a width or adhesion restriction

Let ((T,(B_t)_{t∈ T})) be a graph-theoretic tree decomposition of (G): every vertex occurs in a bag, every edge has both endpoints in a bag, and the bags containing any one vertex form a connected subtree. Assume every induced bag graph (G[B_t]) has a countable triangle-free edge cover. Then (G) has one too.

Root the tree at an arbitrary node. Every nonempty connected subtree has a unique node of minimum distance from the root, and this node is an ancestor of all its nodes: if two candidates, or a candidate and another node, were incomparable, their path would contain their common ancestor of smaller depth, which also lies in the subtree. For every edge (xy), the bags containing both endpoints form a nonempty connected subtree (intersection of two connected subtrees of a tree). Define its home to be the minimum-depth node of this intersection. Order (T) by ancestry and use depth as (r).

For a triangle (xyz), the three vertex subtrees pairwise intersect. They have a common node: choose the vertex subtree whose minimum-depth node (t) is deepest. For each other vertex subtree, choose a node of its intersection with the chosen subtree. The minimum-depth nodes of both subtrees lie on the root-to-intersection path. Since the other minimum-depth node is no deeper than (t), the path from it to the intersection contains (t); hence the other subtree contains (t). Thus the three vertices all occur in the bag at (t). All three edge homes are ancestors of (t). Edges with home (p) are a subgraph of (G[B_p]), so its countable cover restricts to them. The ranked-home theorem applies.

This is stronger than a finite-adhesion gluing assertion: even when neighbouring bags overlap in arbitrarily many vertices or edges, a shared edge has just one home, and distinct depths separate potentially conflicting layers.

## Special trees and consequences for the root

The ranked-home proof works unchanged on any order tree (each lower cone linearly ordered) with a map to the naturals separating comparable nodes. Such a map is the usual specialization of a tree. In particular, any countable-height order tree admits this map by assigning distinct natural numbers to its levels. No bound on the number of incomparable nodes is needed. The common-upper-bound condition is the essential triangle-local condition, rather than an ordinary tree-decomposition axiom.

If a (K_4)-free witness exists, let (kappa) be the least cardinality of its vertex set. Every induced subgraph of cardinality less than (kappa) is coverable by minimality. Consequently, **every ordinary tree decomposition of a least witness contains a bag of cardinality (kappa)**. More generally, no such witness can have ranked edge homes with all home edge graphs supported on fewer than (kappa) vertices. In particular, arbitrarily large systems of finite Folkman gadgets, assembled along a tree of arbitrary overlaps in a manner satisfying the running-intersection condition, cannot be a witness. This excludes a class of recursive constructions even if every finite palette is defeated inside some gadget.

The assumption that the home ranks separate comparable nodes matters. The proof does not handle non-special order trees, or a triangle whose edges have homes in unrelated branches. A successful use of gluing must evade one of the hypotheses, for example by introducing essential non-tree interactions between the gadgets. Neither an arbitrary uncountable chain of gluings nor a cyclic incidence diagram is ruled out by this argument.

## Verification

The written proof above includes the tree-decomposition reduction and the abstract ranked-home argument. The draft `RankedBagGlue.lean` formalizes the latter with the exact upstream cover predicate, not the entire tree-decomposition reduction. The pinned compiler is not present in the current local environment; the source contains no placeholders and requests an axiom audit but its kernel result is pending. No registered reduction or original root is claimed or filed.

Prior related W868 results: [neighbourhood packing](NeighborhoodPacking.md), [triangle multiplicity](triangle-multiplicity.md), [three-local age](three-local-age-obstruction.md). Original source: https://www.erdosproblems.com/595 and https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB595%C2%BB/.
