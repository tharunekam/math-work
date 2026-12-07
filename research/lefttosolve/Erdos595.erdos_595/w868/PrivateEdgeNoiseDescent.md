# Eliminating independent edge noise before local forcing descent

Status: complete written conditional supporting theorem; not Lean checked, not a root proof, not an upstream filing. Extends VertexLocalForcingDescent.md and RandomLocalDescent.md. No finite proof, generator, or native executor files are modified.

## Shared coordinates and clique-private residuals

Work in ZFC, with either finite-condition Cohen forcing or the product fair-coin probability algebra on a ground set I. A positive p forces a K4-free graph G on ground vertices V that is not countably triangle-free coverable. For every unordered pair e={u,v} of distinct vertices let B_e be the Boolean value of p and "e is an edge of G". Call a pair possible if B_e is nonzero; write P for the ground graph of possible pairs.

Suppose there is a partition I=J disjoint union L and countable ground sets S_v contained in J and R_e contained in L such that B_e belongs to the coordinate algebra on S_u union S_v union R_e. Require that for every four-clique of P its six R_e are pairwise disjoint. In particular each edge may have an arbitrary countable private supply of random or Cohen bits, and residual supports may overlap between edges that never belong together to a possible K4. The support of p may be placed in a common countable subset of the S_v if desired; it is not necessary to assume p itself is supported on J.

**Projection theorem.** There is a graph name H in the coordinate forcing on J with edge Boolean values A_e in the coordinate algebra on S_u union S_v, such that (i) in the full extension G is a subgraph of H below p; (ii) H is forced K4-free by the top condition of the J-forcing; and (iii) the projection of p to the J-algebra forces H not countably triangle-free coverable.

This separates the local vertex-support obligation from the private edge randomness. In the Cohen case the earlier vertex-local descent now yields a ground witness without any cardinal bound on J. In the random case it yields one whenever the S_v have eventually synchronized finite exhaustions, including the coherent-rank conditions in CoherentRandomSupports.md. Alternatively if the J-algebra itself has a dense countably 6-linked suborder, the global reflection theorem applies, even without the vertex support bounds.

## Probability-algebra proof

For an edge e write T_e=S_u union S_v. Choose a measurable representative of B_e on the countable product on T_e union R_e (replacing by an equivalent Borel representative if necessary). Define

    f_e(x) = integral 1_{B_e}(x,y) d mu_{R_e}(y),
    A_e = {x in 2^{T_e}: f_e(x)>0}.

Fubini gives mu(B_e minus A_e)=0, so B_e <= A_e in the full algebra. The construction is independent modulo null sets of representative. In particular A_e is zero iff B_e is zero, so a potential four-clique of the A_e must be a four-clique of P.

Fix four distinct vertices with six possible edges. Let T be the union of their four S_v. On the countable product on T union (union of the six R_e), the blocks R_e are disjoint from T and pairwise disjoint. Regard each f_e as a function on 2^T by projection. Integrating the six indicators over the independent blocks gives

    mu(intersection_e B_e) = integral_{2^T} product_e f_e(x) d mu_T(x).

For each x in the intersection of the six A_e the product is strictly positive; if that intersection has positive measure, its integral is strictly positive (the positive set is the union of the sets on which the product is at least 1/n). But the intersection of the six B_e is zero: it would force p and a K4 in G. Therefore the intersection of the A_e is zero. This holds for every ground quartet. Hence H is forced K4-free. Countable support is sufficient to justify ordinary product Fubini throughout; no appeal to pointwise choices of generic coordinates is required.

The construction also works when R_e overlap across unrelated edges. Only the finite product associated with the six edges of a possible K4 is used.

## Cohen-algebra proof

Use the complete Boolean algebras of regular open completions of finite partial assignments. For e put T_e=S_u union S_v. Define A_e in the T_e-algebra to be the join of the cylinder conditions [s restricted T_e] for all finite s on T_e union R_e with [s] <= B_e. Because the finite cylinders on the support are dense below B_e, B_e <= A_e and A_e=0 iff B_e=0. These inequalities refer to the canonical complete coordinate embeddings.

Suppose the six A_e of a quartet have nonzero meet. Choose a finite base condition t on T=union of the four S_v below that meet. Enumerate the six edges. At each edge, the current base condition is below A_e, so it is compatible with the projection of some deciding s_e in the join defining A_e. Strengthen the current base condition by that projection; it remains below the other A_e. After six steps obtain t* extending all six base restrictions. The quartet is possible, so the six residual domains are pairwise disjoint, and no residual coordinate belongs to T. Thus

    t* union (union_e (s_e restricted R_e))

is a finite partial assignment extending all six s_e. It forces p and a K4 in G, contradiction. This proves K4-freeness of H. The sequential strengthening is important: arbitrary six individually compatible projections need not be mutually compatible.

## Ramsey transfer to the smaller forcing

For either algebra let pi_J(p) denote the least element of its complete J-subalgebra above p (the meet of all J-elements above p). It is nonzero. Any nonzero q <= pi_J(p) in the J-algebra has q meet p nonzero: otherwise p <= not q, so pi_J(p) <= not q, contradiction.

Suppose some such q forced a countable triangle-free cover of H in the J-extension. Complete embedding carries that assertion about a named cover into the full extension in the following concrete sense: its ground vertex set, edge sets and index set N are unchanged when passing from the intermediate J-extension to the full one. Covering and absence of triangles are absolute for these sets because the witnesses to failure are finite tuples of ground vertices or edges. Strengthen the full condition to q meet p. The full extension then has that cover of H, and B_e <= A_e ensures G is a subgraph of H there. Restrict the cover to G, contradicting p. Thus pi_J(p) forces H not countably triangle-free coverable. The same argument works for finite K_r and K_s by requiring disjoint residual blocks for the binomial(s,2) edges of each possible K_s.

## Immediate necessary obstruction to a noise-only construction

If all S_v are empty, each projected A_e is either zero or one and H is exactly P, the ground graph of possible edges. In that case the theorem proves P itself is K4-free and countably edge-Ramsey. The same holds if all vertex supports lie in a fixed countable common J: global reflection extracts a ground witness. Hence independent edge noise alone cannot bypass the original construction difficulty. Any potential K4 that the edge noise genuinely destroys must involve shared residual coordinates on at least two of its six edges, unless the shared vertex coordinates already forbid the clique.

The disjointness condition cannot be dropped: on one fair bit (or one Cohen bit) let B_{12} be the event bit=0, B_{34} bit=1 and the other four pair values be one. All four vertices have empty vertex support. The forced graph never contains K4, yet all six projected edges are one. The two opposite edge supports share the same residual coordinate. This finite example checks the projection mechanism, not the necessity of the criterion for all possible descents.

## Frontier

This expands the sufficient Cohen/random construction classes without giving a name that satisfies the full countable-Ramsey condition. A promising candidate may use private per-edge noise and only countably many shared coordinates per vertex, or residual reuse along pairs of edges outside common possible four-cliques. The construction of an actual forced witness remains open. The result neither supplies an unconditional ground witness nor refutes the root; Shelah Sh289's relative consistency still stands.

Base live source: 77238fb3b8582af46376c5dfc40346d0c95cffa7. Native executor status in STATE.json: offline; interrupted UltrafilterProof result unknown. Do not launch a second native compiler or infer pinned verification of this theorem. The finite numerical catalogue and its normal entrypoint remain independent.
