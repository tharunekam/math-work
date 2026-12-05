# Erdős 592. Finite chromatic obstructions on the three-summand carriers

Let γ have three terms in expanded Cantor normal form and let α = ω^(ω^γ). Let G be a triangle-free graph on α and suppose that G has no independent subset of order type α. The proposition below applies to every such γ, including mixed exponents. It also applies to any countably infinite ordinal α = ω^δ.

## Finite witnesses with prescribed location

For every S ⊆ α of type α, finite F ⊆ α, floor ξ < α, and positive integer k, there is a finite A ⊆ S above ξ, disjoint and anticomplete to F, for which the chromatic number of G[A] exceeds k.

**Proof.** Every open neighborhood is independent because G is triangle-free. Consequently each neighborhood has order type below α. The segment through ξ and every singleton have type below α. The subsets of α of type below α form an ideal under finite unions. Indeed, the two-color vertex partition property of an omega power implies that the union of two small sets is small (partition their union into the first set and the remaining part of the second). Delete the segment through ξ, the vertices in F and their neighborhoods from S. The remainder T still has order type α, by that same property. A proper k-coloring of G[T] would partition T into finitely many independent color classes. One class has type α, contradicting the hypothesis. The de Bruijn–Erdős compactness theorem now supplies the finite set A. For this last step one can enumerate T and form the finitely branching tree of proper k-colorings of its first n points. If all finite subgraphs were k-colorable, this tree would have nodes at every level, hence an infinite branch and a proper k-coloring of all T. ∎

## Increasing, mutually anticomplete packets of consecutive induced cycles

Given arbitrary positive integer sequences m(n) and L(n) and arbitrary floors ξ(n) < α, S contains finite blocks A(n) such that the blocks are strictly increasing in the ordinal order, distinct blocks are anticomplete, and G[A(n)] contains induced cycles of m(n) consecutive lengths, all at least L(n).

At stage n, take F to be the union of all previous blocks and enlarge the current floor to cover their maxima. Set ν = m(n) + L(n) and take k to be the finite chromatic bound from Scott and Seymour’s consecutive holes theorem for ν. The preceding proposition gives the next finite triangle-free witness of chromatic number greater than k. The theorem supplies ν consecutive hole lengths, starting at some length at least four. The final m(n) of these lengths exceed L(n). Restrict the block to the union of vertices of selected holes if desired. Holes in one packet may overlap. The proof establishes anticompleteness between distinct packets.

Thus if a full suborder excludes packets of some fixed positive number of consecutive hole lengths beyond a fixed threshold, it contains an independent suborder of type α. This proves a restricted case for every mixed triple. It does not distinguish α from the known negative double omega powers; a proof of the complete Ramsey classification would still have to exclude this obstruction at the three-summand parameter.

## Sources and Lean interfaces

Scott and Seymour, *Induced subgraphs of graphs with large chromatic number. IV. Consecutive holes*, Journal of Combinatorial Theory B 132 (2018), 180–235, DOI 10.1016/j.jctb.2018.03.006, https://arxiv.org/abs/1509.06563. Its theorem concerns finite triangle-free graphs. Compactness is applied before using it.

Schipperus, *Countable partition ordinals*, Annals of Pure and Applied Logic 161 (2010), 1195–1215, DOI 10.1016/j.apal.2009.12.007, https://doi.org/10.1016/j.apal.2009.12.007. The three-term negative relation with blue K₄ leaves the K₃ target open. The published classification boundary is summarized at https://www.erdosproblems.com/592 and https://mathweb.ucsd.edu/~erdosproblems/erdos/newproblems/OrdinalRamsey1.html.

Existing w19 declarations include W19PrincipalPartition.vertexPartition and W19OrderedFinitePatterns.assemble. The latter fixes a graph for each prescribed index ahead of time. In the packet proof, the finite graph and starting hole length may depend on the remaining full set, so use finite-choice recursion with the predicate on each selected block. Mathlib's SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom gives the compactness route with target the complete graph on Fin k. This manuscript is a mathematical proof of a restricted result. It is not a Lean checker receipt.

## A direct mixed-triple criterion using countably many ω-blocks

There is an elementary positive criterion that does not use a theorem about finite graphs. Partition a full suborder S of α into successive blocks B(i), i < α, each of order type ω. This representation exists on every three-summand carrier because ω·α = α. Call an index i good when, for every finite independent F ⊆ S, infinitely many points of B(i) are outside the union of the open neighborhoods of the elements of F.

If the good indices have order type α, G contains an independent subset of order type α. To prove it, schedule all pairs (i,n), for good i and n < ω, in one countable list that visits each good i infinitely often. When i occurs, the previously chosen points form a finite independent F. Choose a point in B(i) outside their neighborhoods, above the last previously chosen point in that block. Each initial segment of B(i) determined by a point is finite, so the choice exists. Each good block contributes a suborder of type ω. Their increasing union has type ω·α = α.

In particular the full triangle conclusion holds when every vertex in S has only finitely many neighbors in each B(i), even when its total degree is infinite. More generally, every countergraph has a subset of block indices of type α such that, for every index in this subset, some finite independent F(i) dominates all but finitely many points of the corresponding block. This follows by applying the two-color vertex partition property to the good and bad indices. One can start with independent ω-blocks by ordinary infinite Ramsey inside each block. Then a dominating F(i) can be chosen disjoint from B(i): discard its vertices in B(i), which have no neighbors there. The size and position of the finite certificates may depend on i; this argument supplies no uniform bound.
