# What reversing an ultraproduct does to countable triangle covers

**Research note, 7 December 2026.** A graph is *coverable* if its edges are a countable union of triangle-free subgraphs. [Erdős problem 595](https://www.erdosproblems.com/595) asks whether some $K_4$-free simple graph is not coverable. The following is a ZFC characterization and a limitation on an ultraproduct strategy. It does **not** decide that question.

**Theorem.** Fix an infinite cardinal $\kappa$ and any prescribed sequence of positive finite palette sizes $g(n)$. There is one array of finite $K_4$-free graphs, every graph in row $n$ forcing a monochromatic triangle for $g(n)$ edge colours. Taking the two ordinary iterated ultraproducts in opposite orders gives graphs $M,N$ with these properties:

1. Both graphs have cardinality $2^\kappa$, diameter at most four, no distinct vertices with identical open neighborhoods, and no $K_4$. Neither admits a finite triangle-free edge cover.
2. $M$ has a countable cover by **bipartite** graphs. $N$ contains every $K_4$-free graph on at most $\kappa$ vertices as an induced subgraph.
3. Both graphs are $\aleph_1$-saturated in the pure graph language. They agree on every $L_{\infty,\omega_1}$ sentence, allowing arbitrary set-sized conjunctions and quantification over countable tuples.

Consequently a witness to 595 exists **if and only if** coverability fails to be invariant under $L_{\infty,\omega_1}$-equivalence among $K_4$-free graphs. If a witness exists, an equal-cardinality pair of the particular form above exhibits the failure. Universality alone does not say that $N$ is a witness.

## The factors

Let $F_r$ be a finite $K_4$-free graph forcing a monochromatic triangle in every $r$-edge-colouring, as supplied by the finite Folkman theorem. Form a finite disjoint union $R_n$ of $F_{g(n)}$ and one representative of every $K_4$-free graph on at most $n$ vertices. For each old vertex $v$ attach a private linker $\ell_v$ and attach all linkers to one new hub $h$: the only new edges are $v\ell_v$ and $\ell_vh$. Call the resulting graph $B_n$. A linker lies in no triangle, so this operation introduces no new clique of order four. Every vertex is within two steps of $h$. Only linkers see $h$, and their old neighbors distinguish them. Each old vertex sees exactly its own linker; the hub sees all linkers, of which there are at least three. This proves the assertions about open neighborhoods.

Fix a free ultrafilter $U$ on $\omega$ and let $J=[\kappa]^{<\omega}$. Choose an ultrafilter $D$ on $J$ containing every cone $C_\alpha=\{s:\alpha\in s\}$, possible by the finite intersection property. For $(n,s)\in\omega\times J$ take an integer
\[
m_{n,s}\ \ge\ \max(3,n,|B_n|,2^{|s|}),\qquad G_{n,s}= B_n\times K_{m_{n,s}}.
\]
This is the categorical graph product: adjacency requires a base edge and **different** tags. Projection preserves edges and has an induced section by choosing a different tag for every base vertex. Thus every factor retains the row's finite Ramsey witness and is $K_4$-free. Its open neighborhoods are products of nonempty open neighborhoods, so comparison of their projections proves the no-twins assertion. A base path of length two to four lifts with arbitrary prescribed endpoint tags: a complete graph on at least three vertices has walks of every length at least two between any prescribed pair. A single edge with equal tags can be traversed in three steps by backtracking; for the same base vertex with different tags use a two-step backtrack. The diameter bound follows.

## Reversing the order

Take $M=\prod_{n\to U}\bigl(\prod_{s\to D} G_{n,s}\bigr)$ and $N=\prod_{s\to D}\bigl(\prod_{n\to U} G_{n,s}\bigr)$. These are ordinary ultraproducts for the two Fubini ultrafilters on the same index pairs. Both ultrafilters are $\kappa$-regular: the $\kappa$ many large sets $\omega\times C_\alpha$ are point-finite. Put $A=\prod_{n\to U}B_n$. There are graph isomorphisms
\[
M\cong A\times K_{2^\kappa},\qquad
N\cong (A^J/D)\times K_{2^\kappa}.
\]
Indeed, ultraproducts distribute over these graph products by taking the two coordinate projections, with inequalities in the tag sorts giving the complete graph on the ultraproduct of the tag sets. For the first order, the inner ultrapower of each *fixed finite* $B_n$ collapses to $B_n$; for the second order the inner base is always $A$. In both orders the tag set has at most $\aleph_0^\kappa=2^\kappa$ elements and at least that many: fix a binary code on each finite $s$, and send $f\in 2^\kappa$ to the tag coding $f\restriction s$ at $(n,s)$. Two functions differing at $\alpha$ disagree on the entire large set $\omega\times C_\alpha$. This also proves the stated cardinality of both graphs. Both displayed projections have induced sections since their bases have at most $2^\kappa$ vertices.

Since $|A|\le 2^{\aleph_0}$, give its vertices distinct binary sequences. Colour an edge by the first coordinate where the two sequences differ. Each colour class is bipartite, and projection pulls the cover back to $M$. On the other side, $A$ contains every finite $K_4$-free graph inducedly, since each fixed finite diagram occurs for all sufficiently large $n$. Given a $K_4$-free $H$ with vertex set contained in $\kappa$, choose for each $s$ an induced embedding of $H\restriction(s\cap V(H))$ into $A$. Map a vertex to its local images, using any fixed filler outside its cone. For each pair, the intersection of its two cones is large; thus distinctness, edges and nonedges are all preserved in $A^J/D$, hence in $N$.

The diameter bound, absence of twins and $K_4$-freeness transfer by Łoś's theorem. For each **fixed** $r$, both products contain $F_r$ even when $g$ is not increasing: its finite diagram occurs in all sufficiently large rows. It follows that no external $r$-edge-colouring avoids a monochromatic triangle. This argument transfers a first-order finite diagram, not an assertion quantifying over arbitrary colourings of a variable graph.

## What saturation detects

For a sentence of finite quantifier rank $d$, whenever $n\ge d$ the factors $G_{n,s}$ and $B_n\times K_\omega$ agree on that sentence for every $s$. In a $d$-round back-and-forth game, keep the base coordinates identical and maintain a partial bijection between used tags. At most $d$ tags are required. The truth value is therefore independent of $s$ on a cofinite set of rows, proving $M\equiv N$ by Łoś in the two orders.

Both product ultrafilters are countably incomplete, witnessed by the decreasing sets $n\ge k$. In a countable language, the usual diagonal argument gives $\aleph_1$-saturation over countable parameter sets: enumerate a finitely satisfiable type, and intersect the $k$th decreasing large set with the large set where the first $k$ formulas can be realized. Choose a local witness for the longest applicable prefix, or an arbitrary point when there is none. The resulting equivalence class realizes the type. All countable partial elementary maps between $M$ and $N$ now form a back-and-forth system: over the current countable domain, transfer a new element's complete first-order type and realize it in the other model. Iterate for countably many new elements; unions of increasing chains preserve partial elementarity. Induction on formulas, using this extension for quantifier blocks, gives $L_{\infty,\omega_1}$-equivalence.

This does not make an **external** countable cover internal. If one could cover either graph by countably many internal triangle-free relations, naming all of them would still give an ultraproduct in a countable language. Every finite subset misses an edge, by the fixed witnesses above. Saturation would give one edge missed by all of them, a contradiction. In particular the explicit countable cover of $M$ cannot consist entirely of internal relations.

Finally, if there is a witness $H$ to 595, take $\kappa\ge|H|$. Coverability passes to subgraphs, so $N$ is not coverable and $M$ is. The reverse implication is immediate. The qualitative logical equivalence also has a shorter proof: take a free countable-index ultrapower of $H$. It contains $H$ and is $\aleph_1$-saturated. It has an $\aleph_1$-saturated elementary submodel of size continuum: start with continuum many vertices (any witness is larger), and close under elementary hulls and realizations of countable types for $\omega_1$ stages, using $\mathfrak c^{\aleph_0}=\mathfrak c$. The smaller graph is covered by first differences, and the same back-and-forth applies. The explicit pair adds equal cardinality, the same finite factors, the two alternating ultraproduct orders, and induced universality.

**Background.** The [problem page](https://www.erdosproblems.com/595) gives the finite Ramsey antecedents and the original infinite question. For the standard ultraproduct and saturation facts see H. J. Keisler, [*The Ultraproduct Construction*](https://people.math.wisc.edu/~hkeisler/ultraproducts-web-final.pdf). This is a written proof, not a kernel-checked submission for 595.
