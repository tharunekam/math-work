# Finite-dimensional twisted homology and triangle covers

Written ZFC supporting theorem, 2026-12-08. This extends the untwisted boundary criterion of IntegralCycleExpansion.md without any assumption on the size or descent property of the fundamental group. It is not a proof of the original Erdős 595; no Lean replay of this note is claimed.

## 1. Flat coefficient systems and the strict Hall inequality

Let G be any simple graph, and K any field. Fix a total vertex order. A finite-rank local coefficient system L consists of a K-vector space L_x of one fixed finite dimension d>=1 at each vertex x, and linear isomorphisms t_xy:L_x->L_y on directed edges satisfying t_yx=t_xy^{-1} and t_yz t_xy=t_xz on every triangle. This is the usual local system on the triangle complex, equivalently on the flag complex. It can be induced by any finite-dimensional representation of the fundamental group on each connected component, but a representation or topology is not needed for the following algebraic proof.

Put the coefficient space of an increasing oriented edge [x,y] equal to L_x, and that of a triangle [x,y,z] equal to L_x. All direct sums have finite support. Define d_1 on an edge coefficient a by -a at x and t_xy(a) at y; define d_2 on a triangle coefficient a by t_xy(a) at [y,z], -a at [x,z] and a at [x,y]. Then d_1 d_2=0, by direct cancellation and flatness. Write Z_L(G)=ker d_2. For a K4-free graph, with no simplices of dimension >=3, this is exactly H_2 of its flag complex with coefficients L.

**Twisted splitter theorem.** For any family A of triangles such that the restriction of d_2 to the direct sum of their full coefficient spaces is injective, there is a binary edge colouring splitting every triangle in A.

For a nonempty finite subfamily B, write f=|B|, e=|E(B)|, v=|V(B)|, and c for the number of connected components of the finite underlying graph. The forest-edge summands of d_1 on a spanning forest are linearly independent in the block sense: if a sum of forest-edge boundaries is zero, a leaf vertex sees only the one incident edge coefficient, transported by an isomorphism or negated, so that coefficient is zero; iterate. Thus rank d_1 >= d(v-c). Because d_2 d_1 is not the relevant composition, we use d_1 d_2=0 to get

  d f = rank(d_2 restricted to B) <= dim ker(d_1 restricted to E(B))
      <= d(e-v+c).

Consequently f<=e-v+c<e, since a nonempty triangle family has a nontrivial connected component. The same inequality holds for every nonempty finite subfamily.

Here is the splitting argument explicitly. In any finite subfamily, Hall's theorem assigns each triangle a distinct incident representative edge. Direct arrows from each representative to the other two edges of its triangle. If some representative cannot reach an unassigned edge, its finite nonempty reachable edge set R consists entirely of representatives and is closed under these arrows. The |R| triangles they represent then have all their edges in R, contrary to the strict Hall inequality. Give each edge the parity of its shortest directed path to an unassigned edge, counting an unassigned edge as distance zero. A representative has an outgoing arrow decreasing the distance by one, so its triangle is split. Extend arbitrarily to other edges. All finite subfamilies therefore have binary splitters, and compactness of the product of two-point discrete spaces supplies a common splitter for A.

In particular injectivity may use any field and any positive finite rank; neither trivial monodromy nor a uniform bound on the total number of vertices is needed.

## 2. Small twisted kernel suffices and arbitrary face charges

Let h=dim_K Z_L(G), as a cardinal. There is a family F of at most h triangles such that projection of Z_L(G) onto the direct sum of their coefficient spaces is injective. For h infinite, take a basis of Z_L(G) and the union of its finite triangle supports (of cardinal at most h); all vectors in Z_L(G) are supported there. For h finite, start with the whole kernel. If the subspace still vanishing on the selected faces is nonzero, select a face on which some vector in it is nonzero. The subspace dimension falls by at least one. After at most h choices the common vanishing space is zero. For h=0 choose no faces.

For **every** choice of one graph edge from each face in F, let R consist of all chosen edges. Every triangle in the complement of R lies outside F, and every twisted cycle in the complement projects to zero on F, hence is zero. The twisted splitter theorem gives a two-colour triangle-safe colouring on the complement. Thus G is countably triangle-coverable iff R is: restriction gives one direction, and a disjoint palette for the complement proves the other. R has at most h edges; if h<=2^aleph0, its nonisolated vertices have cardinal at most continuum. Inject them into binary infinite sequences and colour each edge at the first differing coordinate. Each bit colour is bipartite. This proves countable coverability.

It follows that in any K4-free witness and for EVERY nonzero finite-dimensional local system over EVERY field, the dimension of twisted H_2 is strictly greater than the continuum. For a witness of least vertex cardinal kappa, each such dimension must equal kappa: it is <=d times the number of triangles <=kappa, and the arbitrary face charge graph R would otherwise be a smaller K4-free witness. Isolated vertices of R may be removed, and any graph with finitely many edges is coverable. The argument applies just as well to any noncoverable edge subgraph of a witness; one may choose local systems on that subgraph that need not extend to the whole graph.

No assumption D(pi_1) from the earlier covering-space descent notes is used. This is a direct homological obstruction on the base complex rather than on a cover.

## 3. Exact cycle criterion, including different local systems on different colours

Suppose the edges are coloured in an infinite palette of cardinal mu. For each colour i, consider its monochromatic edge graph G_i. If there is a positive finite-rank flat system L_i on G_i with Z_{L_i}(G_i)=0, the preceding binary splitter refines each i by one bit. Thus the graph is safely mu-colourable (2*mu=mu). Conversely a safe mu-colouring already has no triangles in any colour, so all these kernels vanish. In particular the original countable-coverability is equivalent to countably many edge classes each admitting at least one positive finite-dimensional local system with zero twisted kernel. The systems can have different ranks, fields, and monodromies. The same criterion holds with kernel dimension <= continuum instead of zero, using Section 2 separately on each class. Accordingly, in any countable colouring of a hypothetical witness, one colour class is itself positive and defeats every such coefficient choice at once. This conclusion does not assume that all colour classes use a common system.

For any integer D>=1, the same positive colour class has a finite face family B with |B|>(D+1)|E(B)|, by IntegralCycleExpansion.md Section 3. For EVERY positive finite-rank d system on that finite complex, even one not extending to the ambient graph, the twisted kernel has dimension >=d(|B|-|E(B)|)>d D |E(B)| by rank-nullity. Thus there are finite tests forcing large normalized twisted nullity simultaneously for all ranks, fields and representations. This last inequality is a global finite-family bound, not a claim about local restriction ranks or the existence of an unconditional witness.

## 4. Strict distinction from ordinary rational H_2

For any infinite cardinal lambda, choose lambda copies of a finite triangulated orientable torus, take the barycentric subdivision of each, and identify a single vertex of each resulting complex to one common vertex. The resulting connected one-skeleton is K4-free: each individual barycentric subdivision is flag of dimension two (pairwise comparable faces form a chain), and a clique using vertices from two different copies cannot contain an edge between those distinct-copy vertices. There are no new triangles or shared edges at the identified vertex.

Untwisted rational H_2 has dimension lambda, as the boundary map on faces and edges is a direct sum of the torus boundary maps. Now on each torus take the rational rank-one local system induced by the representation pi_1(T^2)=Z^2 -> Q^times taking (m,n) to 2^m. Identify the coefficient fibers at the common vertex; the edge transports and the triangle flatness equations are entirely inside individual copies, so this defines a flat system on the wedge.

Its twisted top cycle space is zero. For clarity, on a coherently oriented triangulated connected closed surface, a twisted 2-cycle must have equal transported coefficients on the two sides of every edge (orientations are opposite). One may regard each face coefficient as a locally constant section on that face, using the flat transports. The edge equations say that the sections agree along common edges. Around a vertex the incident faces are connected in cyclic order through edges at that vertex, so they agree there too. They glue to a global flat section. A global flat section of the indicated torus system is determined by one scalar fixed under all monodromies, in particular by multiplication by 2. Over Q this scalar is zero. This proves zero twisted kernel for each copy, and the same direct-sum argument on face-to-edge maps proves zero twisted kernel for the wedge.

In particular for lambda>continuum the ordinary rational dimension test gives no small-homology certificate, while the rank-one twisted system yields an actual binary triangle splitter by Section 1. This example is not a Ramsey witness. It shows why it is worth distinguishing genuinely twisted systems from a change of field alone.

## Research status

The theorem is a new supporting reduction relative to the untwisted and covering-space notes on this branch. It does not show that all K4-free graphs admit such a system with small kernel, and it does not produce a graph resistant to every countable colouring. A finite-dimensional system can at most reduce top nullity subject to the face/edge rank bounds above, so dense finite families remain an obstruction to that route. The root theorem, zero-sorry verification, official checker and publication remain pending.
