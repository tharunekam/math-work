# Regular ultrafilters and a universal graph inside one depth fibre

**W868 / Erdős 595.** This is a ZFC representation theorem. It identifies exactly which ultrafilter types can support a mutual edge on a graph with finite backward degrees. For every eligible type it gives a single countably chromatic, K₄-free base whose mutual extension contains every K₄-free graph of the corresponding size. It does not assert that any of these graphs defeats a countable triangle-free edge cover.

## The relation and its obstruction

For a simple graph B with neighbourhoods N(b), and ultrafilters U,V on its vertex set, write

    T_V = {b : N(b) ∈ V},        R(U,V) iff T_V ∈ U.

The **mutual extension** has an undirected edge between distinct U,V exactly when R(U,V) and R(V,U) both hold. This definition uses no order on the ultrafilters. If B is K₄-free, so is its mutual extension. Indeed, for any finite list U₀,…,U_{k−1} with R(U_i,U_j) for i<j, choose b_i recursively from all T_{U_j} with j>i and all N(b_l) with l<i. Every set being intersected belongs to U_i: for old l this follows from b_l∈T_{U_i}. The resulting b_i are pairwise adjacent, hence distinct. The same argument on repeated occurrences of U shows R(U,U) is impossible for any K₄-free B. A principal ultrafilter at b and an arbitrary U have both directional relations precisely when b∈T_U.

Assume now that the vertices of B have a well-order in which Pred(c), the neighbours earlier than c, is finite for every c. For a nonprincipal ultrafilter U, let m(U) be the smallest |A| with A∈U. It is infinite. On a carrier A of this size the trace ultrafilter U↾A = {X⊆A : X∈U} is uniform. Call U **regular on a least-size carrier** when there are m(U) many members of U↾A forming a point-finite indexed family: each point belongs to only finitely many family members. This property does not depend on the chosen least-size carrier: intersect such a family with a second carrier. This is the usual definition of regularity for uniform ultrafilters; see [Keisler, *The Ultraproduct Construction*, Definition 9.1 and Proposition 9.2](https://people.math.wisc.edu/~hkeisler/ultraproducts-web-final.pdf).

For each b∈T_U, the set N⁺(b) of neighbours later than b belongs to U: it differs from N(b) by finitely many points. The family (N⁺(b) : b∈T_U) is point-finite, since a point c belongs to exactly the terms with b∈T_U∩Pred(c). Intersect with a carrier A of size m(U). Counting incidences gives |T_U|≤|A|: each indexed term has a point in A, while each point of A accounts for finitely many terms. Equality supplies a regularizing family on A.

Consequently a **single oriented incidence** R(U,V) between nonprincipal ultrafilters gives

    m(U) ≤ |T_V| ≤ m(V).

A mutual edge gives this inequality in both directions: the two carrier sizes coincide, both trace sizes attain that common cardinal, and both ultrafilters are regular on their least-size carriers. In particular, nonregular ultrafilters have no neighbours among the nonprincipal vertices of the mutual graph. The nonprincipal part splits, with no edges between distinct carrier cardinalities. These necessity assertions require finite backward degrees but do not require B to be K₄-free.

## One base for every regular type

For each infinite κ build a fixed B_κ with a depth map d:B_κ→ω. At stage n put κ distinct new vertices for every finite triangle-free subset S of the already built vertices (including the empty set). A new vertex is adjacent to exactly S among all smaller depths. Put no edges within a depth. This has size κ, is countably vertex-colourable by depth, and has finite backward degrees in any well-order refining depth. It is K₄-free: the latest-depth vertex of any putative clique has its earlier neighbours in a triangle-free S.

**Theorem.** Fix any regular uniform ultrafilter D on κ. Fix any function h:κ→ω for which p=h_*D is nonprincipal. For every K₄-free graph G on at most κ vertices, in the mutual extension of B_κ there is an induced copy of G all of whose vertices U are injective images of the *same* D and satisfy d_*U=p.

Choose a point-finite family (A_ξ : ξ<κ) of members of D. Inject the set of pairs (v,i), v∈V(G), i<κ, into κ by a code a(v,i). Form an auxiliary graph on these pairs with depth h(i). If h(i)<h(j), declare

    (v,i) ~ (w,j)  iff  v~_G w and j∈A_{a(v,i)}.

Read this symmetrically for the other strict order of depths; put no same-depth edges. Projection to G is a graph homomorphism, hence the auxiliary graph is K₄-free. Each (w,j) has finitely many neighbours of smaller depth: every such neighbour has a distinct code ξ with j∈A_ξ. Those neighbours induce a triangle-free graph, or they and (w,j) would form a K₄.

Embed this auxiliary graph induced into B_κ, preserving its *exact* depths. At stage n use a distinct clone for every vertex having the same finite set of already-embedded neighbours; κ clones suffice. Earlier edges and nonedges are both respected, and neither graph has same-depth edges. Write b(v,i) for the resulting image. Let U_v be the pushforward of D along i↦b(v,i). The images for different v are disjoint, so the U_v are distinct, have least carrier cardinal κ, and d_*U_v=h_*D=p.

If v~_G w, fix any outer i. The inner j satisfying h(j)>h(i) and j∈A_{a(v,i)} form a D-large set: every cofinite subset of ω belongs to p. Thus N(b(v,i))∈U_w for *every* i, so R(U_v,U_w). Interchanging v,w proves the reverse relation, not merely its dependence on an imposed order. If vw is a nonedge, no inner point from the other fibre is adjacent, so both relations fail. This proves induced universality.

For every regular D some free depth image exists: along any countably infinite subfamily of a regularizing family, the number of memberships of i is finite at each i and is D-unbounded by finite intersections. Therefore, for a uniform D on an infinite κ, the following are equivalent:

1. D is regular.
2. Two injective images of D have a mutual edge on **some** finite-backward-degree graph.
3. There is a free depth image of D, and for **each** such p the subgraph of the mutual extension of the fixed B_κ on injective copies of D with depth image p contains every K₄-free graph of size at most κ as an induced subgraph.

The theorem gives (1)⇒(3), the two-vertex graph gives (3)⇒(2), and the incidence count gives (2)⇒(1).

One can instead prescribe *any* free p on ω first. On I=[κ]^{<ω} take the filter generated by cones {s:F⊆s}, F finite, and sets {s:|s|∈C}, C∈p. Finite intersections are nonempty because every member of p is unbounded. An extending ultrafilter D is fine, regular (the singleton cones are point-finite), uniform of cardinal κ (a union of fewer than κ finite sets cannot cover κ), and the size map has image p. Identify I with κ and apply the theorem. Thus **every prescribed free depth fibre** already contains a universal subgraph. In contrast each principal depth fibre is edgeless, since a single depth is an independent set.

## What the reduction leaves open

For a K₄-free base B, its **ordered** extension (forward R according to any fixed total order), hence also the mutual subgraph, has vertex chromatic number at most |B| when B is infinite. To see this, for each U choose a finite inclusion-maximal clique C_U in B[T_U] (empty if its trace is empty). Two forward-related vertices U,V cannot have the same C: T_V∈U and each N(b) for b∈C lies in U. Their intersection supplies a point in T_V joined to every member of C, contradicting maximality there. There are at most |B| possible finite C. Binary codes of these vertex colours then yield a triangle-free edge cover with at most the least infinite ν such that |B|≤2^ν, by splitting edges at their first differing bit. In particular no base of size at most the continuum produces an Erdős 595 witness, however many ultrafilters the base has.

The restriction to countably supported free ultrafilters on a finite-backward-degree K₄-free base cannot rescue a bigger ambient base either. For each such U choose a countable A_U∈U. Its trace T_U is countable by the incidence bound; since T_U∉U, P_U=A_U∖T_U is a countable member of U. Give U the partial sign assignment + on P_U and − on T_U. Any forward edge U→V has a coordinate in P_U∩T_V. In general graphs with countable partial sign assignments whose endpoints disagree at a shared coordinate on every edge have countable triangle-free covers: enumerate each local domain without repetition, fix an order on the vertices, and label each edge by the two local indices of one conflicting coordinate and the sign at the earlier endpoint. A putative monochrome x<y<z makes the witnessed x-index agree with both later y- and z-indices, while the x-role index at y also agrees with that z-index. The two local indices at y therefore coincide, yet its two required signs are opposite. Principal vertices of B_κ themselves are countably chromatic; edges between principal and nonprincipal vertices form a bipartite graph.

What remains is to produce a countably edge-Ramsey K₄-free subgraph on a larger base. Universality transports such a graph if it exists; neither the cardinal bounds nor regularity force one. This note supplies no unconditional solution or upstream theorem receipt.
