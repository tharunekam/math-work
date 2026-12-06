# A three-local age obstruction to finite-tuple coupling

This extends the single order-pattern obstruction to arbitrary finite-tuple graph interpretations over a broad class of relational structures. It permits mixed coordinate directions and arbitrary countable unions of pair types, not just Cartesian edges. It is a construction barrier, not a resolution of the $250 root.

## Theorem

Let M be a structure in a finite relational language (no functions), with the following property of its age (the finite structures admitting induced embeddings into M):

**Three-local age.** A finite structure B in the language belongs to the age of M whenever every induced substructure of B on at most three elements belongs to that age.

Form a graph G whose vertices are tagged injective finite tuples of M, with countably many tags. The tag determines tuple length. The domain for each tag is any union of complete single-tuple diagrams. Adjacency between two tagged tuples depends only on their tags and the complete labelled induced diagram of the ordered pair of tuples, including equalities between coordinates. No uniform definability assumption beyond this diagram-invariance is needed. Then if G is K4-free it has a countable triangle-free edge cover.

The conclusion holds also for a graph interpreted on equivalence classes of such tuples, provided the pullback domain and adjacency are diagram-invariant. Pullback of a loopless graph is loopless and preserves K4-freeness, since adjacent vertices have different images. A countable edge colouring of the pullback restricts to a choice of representatives and hence gives one on the quotient.

## Proof

Fix any total order on the vertices of G. For an edge, list its endpoints in that order and use as colour the two tags and the complete labelled pair diagram. There are countably many colours: for each fixed pair of tags there are finitely many possible diagrams. A colour with two different tags is bipartite, so a monochromatic triangle must have one tag and one tuple length t. Write its endpoints in increasing vertex order as a,b,c. The labelled diagrams of (a,b),(a,c),(b,c) all agree; in particular their single-tuple diagrams agree.

**Aligned overlaps.** If a_i=b_j, equality of pair diagrams gives a_i=c_j and b_i=c_j. Hence b_i=b_j, and injectivity gives i=j. The same argument applies to a_i=c_j and b_i=c_j by transferring the equality back to (a,b). For each i, equality at (i,i) holds for one of the three pairs if and only if it holds for all. Thus the three supports are a delta-system with a common core C, and the core appears at exactly the same coordinate positions in all tuples. All other coordinates are pairwise disjoint petals. Because the vertices are distinct and have the same tag, the petal is nonempty.

**Four-petal amalgam.** Introduce a finite structure B with one copy of the core and four disjoint copies P_0,P_1,P_2,P_3 of the noncore coordinate positions. For any relation symbol and any ordered list of arguments from B meeting at most three petals, transport the arguments, preserving coordinate positions and the relative order of the occupied petal indices, into the original a,b,c diagram. Declare the relation to have its truth value there. For a list meeting no petals use the core. For a list meeting one or two petals, the choice of which one or two among a,b,c is irrelevant: their complete one- and two-tuple diagrams agree. For a list meeting exactly three petals use a,b,c in that order. Lists meeting four petals may be assigned arbitrary truth values (for languages of arity at most three none exist).

Every induced substructure of B on at most three elements embeds into M: map its at most three occupied petals in order to the corresponding petals of a,b,c, and the core to the original core. This single map respects every relation on the chosen elements, since restrictions of the triple diagram to any one or two petals agree. The three-local age hypothesis gives an induced embedding of the whole B into M.

For each of the four petals form the tagged tuple of its coordinates and the common core. Its single-tuple diagram is that of a, so it lies in the domain. Every pair in increasing petal order has the complete labelled diagram of (a,b), hence is an edge. The four vertices are distinct, giving K4, a contradiction. Therefore the original countable pair-diagram colouring avoids all monochromatic triangles. The colour classes supply the required countable cover.

Repeated coordinates in the original tuples do not change the conclusion: refine each tag by its coordinate equality pattern and replace the tuple by its injective list of distinct coordinates in first-occurrence order. This preserves diagram-invariance and uses only countably many tags.

## Consequences for the construction search

* For the structure consisting of an infinite linear order, the age is exactly the finite linear orders, and being a linear order is checked on at most three elements. This extends the previous single-type rational edge-image argument to an entire finite-support graph with arbitrary mixtures of pair types, and needs no dense-order assumption.
* An arbitrary-cardinality base containing every finite triangle-free graph as an induced subgraph, but itself triangle-free, has three-local age. Thus even finite-tuple graph interpretations that use edges and nonedges of a universal triangle-free parameter graph cannot produce the requested K4-free witness. Likewise a base with age all finite ordered triangle-free graphs: the order and triangle-free constraints are both three-local. This excludes a coupling using such a base rather than independent Cartesian directions.
* For general relational ages, the proof yields a precise necessary failure condition: if an interpreted K4-free graph defeats this countable pair-diagram colouring, some monochromatic triangle has a four-petal amalgam whose every induced substructure on at most three elements is in the age but which is not itself in the age. This statement is not a sufficient construction criterion. For example, if the parameter age is all finite K4-free graphs, the singleton-tuple interpretation is the parameter graph itself, and the obstruction may simply reproduce the unresolved root.

The genuinely new requirement for this construction scheme is a non-three-local age, or a domain/adjacency relation not determined by finite diagrams. A four-vertex exclusion in the parameter age is the first possible barrier to the four-petal replication. This does not imply that all non-three-local ages yield witnesses.

## Verification boundary

The elementary aligned-overlap lemma and exact common-core equivalences are formalized separately in `research/math-fleet/workers/w868/experiments/AlignedPetals.lean`, with explicit axiom audits. The full age/amalgamation theorem above is a written proof; its Lean formalization and the pinned checker replay are not yet established. No catalog proof or submission is claimed. Prior work: [canonical edge images](canonical-edge-images.md), [reduced-product obstruction](reduced-product-obstruction.md), [Cartesian budget barrier](product-budget-barrier.md).
