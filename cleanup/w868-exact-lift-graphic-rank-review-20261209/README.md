# Heterogeneous window review: exact lifted graphic rank and fractional certificates

2026-12-09. Scoped supporting mathematics, not a root statement review, not a Lean result, not a solution of Erdős 595. Original argument and notation: W868, HeterogeneousTransportWindows.md at c3cc5a1d64ba1f32e5d59ee0c052141a2cd66d9c, building on the cited Følner and section-restricted homology work. This review is on a distinct branch for owner examination.

## 1. Review of the pinned argument

The five requested components pass the following mathematical checks.

* The selected face boundary lands in the edge target with exactly the union windows described. Its composite with the vertex boundary is zero by triangle flatness, including in characteristic two. Each forest edge coordinate vector is killed in turn by leaf elimination; the transport on the leaf fiber is injective. This yields the stated rank bound for any forest. Nonnegative weights permit extension of a forest to a spanning forest.
* The local window condition (W_D) gives the finite face-to-edge density inequality after dividing by the common positive size. Shared-edge adjacency components have disjoint edge sets; summing the inequalities does not require compatible gauges. Hall with D slots per edge gives representatives, then the conflict graph has an orientation of outdegree at most D (retain one witnessing arrow when duplicate conflicts occur). Every induced subgraph satisfies the same edge bound, so deletion of vertices of degree at most 2D, followed by reversal, gives the finite coloring. Compactness applies to the fixed palette.
* The detecting family P exists: in finite dimension the coordinate functionals separate points and span the dual; in infinite dimension the union of finite supports of a basis has cardinality at most the infinite dimension. Project the selected lifted face coordinates to base faces. A cycle supported away from those base faces must be zero. Deleting one base edge per detecting face eliminates all cycles. For small h, the chosen edges involve at most 2h endpoints (with the zero case separate); the first differing binary digit of distinct endpoint codes gives a safe countable coloring when the endpoints have cardinality at most the continuum. In a least witness, fewer than kappa vertices are instead covered by minimality.
* For any countable edge coloring of a least witness, at least one monochromatic graph is not countably splittable, by countably many refinements. Removing the vertices in P, or any further set of fewer than kappa vertices, preserves that obstruction: internal edges are splittable by minimality, crossing edges are bipartite. At stage beta<kappa, the union of previous finite vertex supports has size at most max(aleph_0,|beta|)<kappa. This needs no regularity assumption; kappa is uncountable because all countable graphs admit countable edge colorings. Failure of every finite face density bound then gives the claimed disjoint connected families.
* In any gauge, the windows on edges lie in F together with the images under the requisite least-to-middle transports. In a tree-normalized gauge the relevant maps come from actual loops (paths from the root through a tree, one edge, and back along the tree). The lower bound implies the displayed expansion, as the underlying graph of a shared-edge connected triangle family is connected and its cycle rank q>0. A finite invariant orbit would supply an F with expansion ratio one. This is an obstruction to Følner windows for that finite set, not a claim of a free subgroup. The finite wedge example has the claimed lack of a global Følner action and its single triangle has a free lifted edge.

No change to the pinned argument is required. The following improvements are separate from its original claims.

## 2. Exact lifted graphic rank: an arbitrarily stronger bound

Use the original selected lifted face list A, and let J be the *finite actual lifted graph* consisting of precisely their lifted edges and incident vertices. Let f=|A|, e=|E(J)|, v=|V(J)| and c be the number of connected components of J (all zero if A is empty). Put q(J)=e-v+c.

Over every field, the boundary from edge chains of J to vertex chains has rank exactly v-c. Indeed the sum of coefficients on each connected component is zero for every image vector, giving the upper bound. Restricting the boundary to a spanning forest of J gives v-c independent columns by leaf elimination, giving the lower bound. Thus the selected face boundary lands in a space of dimension q(J), and rank-nullity gives

    dim Z_A >= max(0, f - q(J)).

This uses no common gauge, regularity, or equal window sizes. It dominates every weighted base-forest bound in the pinned note: the lifts of the base forest edges within their windows form a forest in J (alternatively use the original injection); hence v-c >= sum_{e in T} w_e. Also e=sum w_e. Taking a maximum-weight base spanning forest cannot do better than the actual lifted graphic rank. This statement concerns a lower bound, not a formula for arbitrary face-boundary rank.

**Unbounded strictness, even for K4-free bases and equal-size windows.** For r>=1, glue r copies of the octahedral graph K_{2,2,2} along the same pair of opposite vertices (one part of size two), with all other vertices distinct. There are no shared edges. The result is K4-free, since any clique meeting the private vertices of two copies would lack a cross edge, and each individual copy is tripartite. Take all 8r triangular faces, use the trivial r-sheet cover and select exactly one lift of every face, in sheet i for copy i. All w_e=1. The base has 4r+2 vertices and 12r edges; its spanning forest has 4r+1 edges. The old lower bound is 8r-12r+(4r+1)=1. But J is the disjoint union of r octahedra, with 6r vertices, 12r edges, r components. The new bound is r. In fact the selected cycle dimension is exactly r over every field: on each octahedron each edge is incident to precisely two faces and its dual face graph is connected, so all cycle coefficients are determined by one; the consistently oriented sphere boundary is a nonzero cycle. This is an unbounded improvement in the *rank bound*, not a claim of strictness of the full window hypothesis.

An independent modular matrix regression (verify.mjs) checks both boundary ranks for r=1,...,16 over F_2,F_3,F_5,F_7 (64 field/example pairs, 400 assertions). The proof above, rather than the finite regression, establishes all r and fields.

## 3. Fractional heterogeneous certificates

For a finite nonempty base face family B let J_j be the actual lifted graph of any finite selected face window family indexed by j, with n_{ja} selected lifts of face a in B, possibly zero and not necessarily constant. Write q_j=q(J_j). A weaker sufficient certificate is a finite list of these families with nonnegative real weights lambda_j satisfying

    sum_j lambda_j n_{ja} >= 1     for every a in B,
    sum_j lambda_j q_j <= D |E(B)|.

No disjointness or consistency of the different selections is required. This contains (W_D): take the single original family with lambda=1/n; the exact q is bounded above by the weighted base-forest residual. It also permits connected-family tests and mixtures with unequal sizes or missing faces.

If the algebraic lifted top cycle space vanishes, each f_j=sum_a n_{ja} <= q_j by Section 2. Summing with lambda_j gives

    |B| <= sum_j lambda_j f_j <= sum_j lambda_j q_j <= D |E(B)|.

The original Hall/conflict/compactness proof therefore gives a (2D+1)-color edge splitter under these fractional certificates. The same small-cycle deletion argument applies, since any remaining base family is one of the original test families, and selected lifts use only its edges. These are strictly more permissive forms of the test data; no example separating the global sufficient hypotheses is asserted here.

If the entire lifted cycle space has finite dimension h, the same proof gives the quantitative version

    |B| <= D |E(B)| + h sum_j lambda_j.

Indeed the kernel of each selected face boundary is a subspace of the full cycle space, so f_j <= q_j+h. In particular, equal-size windows of size n give the error h/n. If for every B the certificates can be chosen with sum lambda_j arbitrarily small (or merely h sum lambda_j<1), the original (2D+1)-color conclusion holds on the entire graph without deleting any edge, since |B| and D|E| are integers. More generally, for finite h, the original (W_D) alone implies a finite splitter of size at most 2(D+ceil(h/3))+1 without deleting edges: n>=1 and every nonempty triangle family has at least three edges, so |B|<=D|E|+h<=(D+ceil(h/3))|E|. This last bound is sufficient, not claimed optimal.

## 4. Least-witness consequence with arbitrary windows

In the zero-cycle monochromatic residual from the original proof, choose its disjoint families B_beta with |B_beta|>m_beta |E(B_beta)|. For any fractional selection covering each face with weighted multiplicity at least one, Section 3 shows sum_j lambda_j q_j >= |B_beta|>m_beta |E(B_beta)|. Thus even the optimized actual-lift graphic-rank certificates (including finite mixtures and unequal windows) fail at the same fixed finite supports. In the original equal-size case the exact residual q(J) is at least n|B_beta|. The original gauge-dependent expansion conclusion is unchanged.

This is a mathematical review of a support lemma only. No native Lean checker, axiom report, original problem solution, root review, or upstream submission is claimed.
