# Sparse-edit witness certificates from global Ramsey maximality

2026-12-04. New unconditional written argument. This is a stronger route than the preceding conditional weak-anchor bottleneck: it removes the need to assume large local witness packings, or to estimate the restricted single-flip transversal census, for bounded-edit reuse. It uses maximum order at the FULL graph minus one vertex to build a small deterministic obstruction certificate.

## 1. Exact bounded-edit local certificate

Let C be any maximum-order (k,k)-avoider, k>=3, N=R(k,k)-1, and v any vertex. Let P be its red-neighbor pattern on U=V(C)\{v}. Fix d>=0. There exists a set H_v subset U, depending only on C,v,d, with

    |H_v| <= C_d(k) = 2b*(b+1)^(2d),  b=2(k-1),         (35)

with the following property: whenever v belongs to a deletion set E and E is disjoint from H_v, NO two new vertices in an avoiding extension of C[V\E] can both have patterns within Hamming distance d of P restricted to V\E. This holds regardless of their mutual edge color and of every other new vertex and interface edge.

Proof. Fix one possible color c of the edge between two new vertices, a,b. Work first on the FULL retained graph C-v. For any partial flip set S of row-coordinate pairs (a,u) or (b,u), u in U, form both new rows by taking P and flipping exactly the coordinates in S. Color the new-new edge c. This graph has N+1 vertices; the exact Ramsey threshold proves that it contains a monochromatic K_k. Choose one such clique K_S for EVERY S. It necessarily contains at least one of a,b because C-v is avoiding. Let W(S) be the set of row-coordinate pairs of edges from its new vertices to its old vertices. There are at most 2(k-1)=b such coordinates. Every old vertex of K_S is the projection of at least one coordinate in W(S). The colors of the old-old and new-new edges of K_S never change.

Build a finite tree rooted at S=empty. At any node S, include the old vertices of K_S in the certificate. Until depth 2d, take a child S union {x} for each x in W(S) (repeated nodes or coordinates are harmless). There are at most 1+b+...+b^(2d) nodes, at most (b+1)^(2d), and each contributes at most b old vertices. Do this for both colors c, take the union H_v, giving (35).

To prove the property, suppose after deleting E missing H_v that two final rows avoid K_k. Encode their edits by F, a set of row-coordinate pairs on retained U\E, with |F|<=2d. Starting at S=empty, maintain S subset F. The witness K_S survives the deletion, since all its old vertices lie in H_v. If W(S) is disjoint from F\S, its new-old colors agree in the partial and final assignments, so the witness is still monochromatic, contradiction. Otherwise follow a child adding one coordinate in W(S) intersect (F\S). Each such step increases |S| by one. Within at most 2d steps the path must terminate at a node whose witness agrees with F, a contradiction. Neither individual feasibility of intermediate patterns nor the existence of a fixed local maximum clique family is assumed. This proof works with a total two-row edit budget 2d, which is even more permissive than the separate d budgets.

Equivalently, the abstract witness-guided tree supplies a finite coordinate certificate A of size <=b*(b+1)^D such that for every |F|<=D one finds S subset F with W(S) subset A and W(S) disjoint from F\S. The new Lean draft formalizes precisely this abstract lemma, including its card bound and terminating search, without any graph-specific assumptions. Projecting row coordinates to old vertices and applying maximum-order Ramsey attainment gives the written graph statement (35).

## 2. Unconditional random-deletion barrier at separated scales

Take h=R(ceil(.95k))-1 along the full-scale k-limsup subsequence of AnchorCore.md. Write L=limsup log2 R(k,k)/k >=1/2, q=(h-1)/(N-1)<=2^((-.05L+o(1))*k). Choose E uniformly among h-subsets. Call v in E bad when E meets H_v. Since H_v is fixed before E and excludes v,

    P(v bad | v in E) <= C_d(k)*q,
    E[number of bad anchors] <= h*C_d(k)*q.              (36)

Every other anchor can support at most one new radius-d row, unconditionally. For a bad anchor use the previously proved exact edit-mask fiber bound (28). On the high-probability event t_v<=19 for ALL deleted vertices, its size is at most

    M_d(k) = 2^(20+d) * sum_(j=0..min(d,2(k-2))) binom(2(k-2),j)
           <= 2^(20+d)*(d+1)*(2k)^d.                    (37)

This event is independent of the choice of d and the certificates; no probabilistic independence between the events is required. Assign each near-row vertex to one anchor. Then the number of radius-d rows in any avoiding extension is at most h+(M_d(k)-1)*number of bad anchors. By Markov and (36), it is <=h+o(h) with probability 1-o(1) whenever

    M_d(k)*C_d(k)*q -> 0.                               (38)

For every fixed d this holds, without any weak-anchor hypothesis. More strongly it holds for d=o(k/log k), and for d=floor(k/(200 log2 k)): the log2 of the product M_d C_d is at most (3d+1)*log2(2k)+d+O(log(d+1)), hence at most .015k+o(k) in the last case, whereas log2 q <=-.025k+o(k). Thus fixed relative amplification via near rows fails even at a growing edit radius of order k/log k. This supersedes the conditional near-row census obstacle for typical deletions. It still does not exclude an exceptional +1 gain from the small bad-anchor set, or new rows outside this radius.

## 3. Deterministically choose deletions with every anchor good

For every v choose its certificate H_v as above. Form an auxiliary undirected graph on V(C), joining distinct v,u when u in H_v or v in H_u. Its edge count is at most N*C_d(k). By the elementary average-degree independence bound it has an independent set of size >=N/(2*C_d(k)+1). For example, choose a uniform ordering and retain each vertex preceding all its neighbors: the expected independent-set size is sum_v 1/(deg(v)+1) >= N^2/(2|edges|+N), by Cauchy-Schwarz. Any subset E of this independent set misses H_v for every v in E. Hence every avoiding extension of C[V\E] has at most |E| near-row vertices, with no o(h) slack. If all its |E| new vertices lie within radius d of some original deleted row, the assignment to anchors is a bijection; two new vertices can never use the same anchor.

Along the full-scale limsup sequence, h<=2^((.95L+o(1))*k) while N=2^((L+o(1))*k). For d=floor(k/(200 log2 k)), log2 C_d<=.01k+o(k)<.05 L k, so such a deterministic E of size exactly h exists for all sufficiently large k on that sequence. This is not an assertion about every E or a means of constructing a larger graph. It provides local exact rigidity at a substantial deletion scale and reduces the genuine remaining construction to rows that are far from every reused pattern, or to strategically chosen certificate-intersecting deletions.

## 4. Next direction

The remaining obstruction is no longer a lack of control over bounded edits of old rows. For typical separated-scale deletion, all but o(h) possible near-row mass is rigid; for a carefully chosen deletion all near-row fibers are rigid. A successful robust splice must therefore create macroscopically many genuinely far rows, or exploit atypical certificate intersections to obtain a strict (possibly only +1) improvement. The next precise question is whether the maximum-order certificate method can be extended to coordinated replacements involving several distinct anchors, or whether far-row feasibility can be bounded via the mixed-pin identities. No explicit independent limit value or convergence proof is established.

Verification: SingleFlip passed hosted run 47374700752 with 39 actual axiom audits across eight modules; zero errors/warnings and permitted axioms only. It is promoted unchanged. The new SparseEditCertificate Lean draft formalizes the abstract finite tree certificate. Its graph application, random-deletion argument and deterministic independent-set consequence above are written proofs. The draft has not yet passed Lean; no independent subagent available. No parent official check or upstream filing.
