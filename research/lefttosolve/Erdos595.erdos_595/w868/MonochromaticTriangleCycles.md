# Countable triangle covers and monochromatic finite 2-cycles

Let $G=(V,E)$ be any simple graph, of arbitrary cardinality. A **triangular 2-cycle** is a nonempty finite set $Z$ of distinct triangles such that each graph edge belongs to an even number of the triangles of $Z$. Its edge support is the union of their edges, not their mod-2 sum (that sum is zero). Write $\mathcal T(G)$ for the hypergraph on $E$ whose hyperedges are the edge triples of triangles, and $\mathcal C(G)$ for the hypergraph on the same set whose hyperedges are the edge supports of triangular 2-cycles. A proper hypergraph colouring means that no hyperedge is monochromatic.

**Theorem.** For each cardinal $\mu$, a proper $\mu$-colouring of $\mathcal C(G)$ refines to a proper $2\mu$-colouring of $\mathcal T(G)$. Every proper colouring of $\mathcal T(G)$ is already proper for $\mathcal C(G)$. In particular, for every infinite $\mu$ and every $G$,
\[
 \mathcal T(G)\text{ is }\mu\text{-colourable}
 \quad\Longleftrightarrow\quad
 \mathcal C(G)\text{ is }\mu\text{-colourable}.
\]
The two least palette sizes are equal whenever either is infinite. The factor two cannot be omitted uniformly for finite palettes: one triangle has no triangular 2-cycle but needs two edge colours.

Consequently, the original Erdős 595 assertion is equivalent to the existence of a $K_4$-free graph such that **every countable edge colouring contains a monochromatic finite triangular 2-cycle**. This strengthens the requested monochromatic configuration but does not construct the witness or settle its existence in ZFC.

## Why two signs suffice

For a triangle $T$ let $b_T\in\mathbb F_2^{(E)}$ be its incidence vector. If a family $\mathcal A$ of these vectors is linearly independent, there is a two-colouring of all of $E$ that splits every triangle in $\mathcal A$.

First take a nonempty finite subfamily. Form the integer zero-one matrix $A$ whose rows are the three edge incidences and whose columns are the edges in their union. For each individual column edge $e=uv$, append the unit row $1_e$. The augmented rows remain linearly independent modulo two: every old row has zero vertex-boundary, whereas the vertex-boundary of $1_e$ is $1_u+1_v\ne 0$. Some full-row-rank minor of the augmented matrix therefore has odd determinant. In particular the same augmented rows are linearly independent over $\mathbb R$; this uses an integer minor, not a field embedding from $\mathbb F_2$ to $\mathbb R$.

The real row span of $A$ omits $1_e$ for every column. Thus no coordinate functional vanishes identically on $\ker_{\mathbb R}A$. A real vector space cannot be the union of finitely many proper linear subspaces, so there is one kernel vector nonzero at every column. Its three entries on any row sum to zero and are individually nonzero. They therefore have both signs. These signs give the required colouring on the finite union of edges and extend arbitrarily elsewhere.

For infinite $\mathcal A$, each demand that a triangle have both signs is clopen in the compact product $\{-,+\}^E$. The finite argument gives the finite intersection property and therefore one colouring satisfying all demands. An empty family is immediate.

Now fix a proper colouring of $\mathcal C(G)$. Within each edge colour class the boundary vectors of all its triangles are independent: a dependence over $\mathbb F_2$ would be exactly a nonempty finite triangular 2-cycle in that colour. Refine the class by the two signs just constructed. This proves the theorem.

## Every choice from the dependent triangles retains a witness

Choose a set $R$ of triangles such that $\{b_T:T\in R\}$ is a basis of the span of **all** triangle boundary vectors. Write $F=\mathcal T_{\mathrm{faces}}(G)\setminus R$ for the remaining triangles. For each $T\in F$ choose any one of its three edges $e_T$, allowing repeated choices. Let $B$ be the spanning subgraph of $G$ with edge set $\{e_T:T\in F\}$. Then
\[
 G\text{ is countably triangle-coverable}
 \quad\Longleftrightarrow\quad
 B\text{ is countably triangle-coverable}.
\]
Indeed, restriction gives one direction. Every triangle of the edge complement $G\setminus E(B)$ belongs to $R$, because each omitted face lost its chosen edge. The sign lemma covers that complement by two triangle-free layers. Using two colours distinct from those of a cover of $B$ handles mixed triangles as well. The equivalence holds for **every** boundary basis and **every** such edge choice; it does not require a simultaneous matching. For a finite cover by $t$ layers on $B$, the same argument gives at most $t+2$ on $G$.

Here is the precise cardinal bound. The triangle boundary map $\partial_2$ has one domain basis vector for each triangle. For $T\in F$ let $R_T\subseteq R$ be the unique finite set such that $b_T=\sum_{S\in R_T} b_S$. The vectors $T+\sum_{S\in R_T} S$ form a basis of $\ker\partial_2$: projection onto the coordinates indexed by $F$ sends them to distinct units, and subtracting their indicated linear combination from any finite chain in the kernel leaves a dependence among the independent members of $R$, necessarily zero. This argument works for infinite-dimensional spaces without subtracting infinite cardinals.

If $G$ is $K_4$-free, its flag complex has no 3-simplices, so $\beta_2=\dim_{\mathbb F_2}H_2=\dim\ker\partial_2=|F|$. Thus $B$ has at most $\beta_2$ edges and at most $2\beta_2$ nonisolated vertices. In particular, $\beta_2\le 2^{\aleph_0}$ implies a countable triangle cover: assign distinct binary real codes to the nonisolated vertices of $B$ and colour each of its edges by the first differing bit position. Each such layer is bipartite. For a hypothetical witness of least possible vertex cardinal $\kappa$, its compressed subgraph is again a witness, so $\beta_2=\kappa=|E|>2^{\aleph_0}$. For graphs with tetrahedra the linear results still hold with $\dim\ker\partial_2$; one cannot in general replace it by the flag-complex Betti number.

## What the monochromatic surface assertion means

From a finite triangular 2-cycle, take separate copies of its triangles. Pair the even number of occurrences of each edge, gluing each pair by identifying equally labelled endpoints. At a resulting vertex, the link is a finite union of circles: each incident corner contributes a link edge and pairings give degree two. Split that vertex according to its link components. The resulting finite closed surface, possibly disconnected and not necessarily orientable, maps to the flag complex of $G$. Each original face is used exactly once. One may subdivide to replace this gluing of triangles by an ordinary triangulation. Starting with a nonzero cycle minimal under inclusion of its **face set** gives a connected surface: distinct surface components would give smaller disjoint nonzero sets of faces with zero boundary. The map can identify distinct source edges or vertices. No embedded surface, prescribed genus, or single fixed surface type has been proved unavoidable.

The simplicial-chain conventions here are the usual ones, for example [Hatcher, *Algebraic Topology*, §2.1](https://pi.math.cornell.edu/~hatcher/AT/ATpage.html). The colouring and compression claims are proved above; this is mathematical research evidence, not a native Lean verification.
