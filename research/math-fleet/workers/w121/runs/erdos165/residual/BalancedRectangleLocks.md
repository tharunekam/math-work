# Balanced rectangle rank locks: the sharp small-square obstruction

W121 generation 27, Erdős 165. Auxiliary deterministic theorem and counterexample to a proposed surgery strategy. No asymptotic equivalent, improved Ramsey coefficient, or priority claim.

## Row inclusions and signed bicliques

Use the edgewise cross-augmented split F_c from CrossAugmentedSplitting.md, with independent split set X. Let P={x_1,...,x_m} subset X and Q={u_1,...,u_m} subset V(H)-(X union Y), and suppose every x in P is adjacent in H to every u in Q. Triangle-freeness makes Q independent. Define A_x={u in Q:c(x,u)=1}.

If some A_x is empty or Q, then Q together with the opposite copy of x gives an independent (m+1)-set in F_c-Y, supported in P union Q.

Otherwise put
    C = union { A_y minus A_x : x,y in P, A_x proper subset A_y }.
If C is not Q, take u in Q-C. Select u and the m copies x_{1-c(x,u)} for x in P. The exterior vertex sees none of the chosen copies. Copies of the same label are nonadjacent. For any opposite-label pair, rename its rows x,y so u is absent from A_x and present in A_y. The copies have labels 1,0 respectively. The condition u not in C implies A_x is NOT a subset of A_y, so choose v in A_x-A_y. This exterior vertex has exactly the two selected labels at x,y. It witnesses nonadjacency of their copies in the augmentation. Additional exterior vertices cannot destroy a witnessed nonedge. Thus the selected (m+1)-set is independent.

For the pure K_{m,m} with no other exterior vertices, row inclusion is exact: x_1 is adjacent to y_0 iff A_x subset A_y. For nonempty U subset Q, each eligible row contributes at most one copy: label 1 is allowed precisely when A_x is disjoint from U and label 0 precisely when U subset A_x. All other rows are ineligible. Write t(U) for the number of ineligible rows, and B_U for the bipartite inclusion graph between the two eligible classes (x_1--y_0 iff A_x subset A_y). The exact rank of the largest independent set with exterior part U is
    |U| + m - t(U) - nu(B_U).
This follows from the matching/cover theorem, or the exact maximum over subsets of the left class as in CrossAugmentedSplitting.md. For U empty the copy rank is m, since all m fiber edges remain and one layer is independent. Consequently the pure balanced biclique is safe exactly when nu(B_U) >= |U|-t(U) for every nonempty U. In an arbitrary ambient graph the actual eligible copy graph has a subset of these edges, so these inequalities remain necessary for local rank <= m. The constant-row or uncovered-column test above is the elementary singleton consequence. In particular, if the row sums all coincide, or the sum of the sizes of all proper-inclusion differences is less than m, the local rank necessarily increases.

## Universal K3,3 obstruction

For m=3, after excluding constant rows every A_x has size one or two. There are at most two ordered proper-inclusion pairs: if s rows have size one, the number is at most s(3-s)<=2. Each proper-inclusion difference has exactly one element. Hence |C|<=2<3. The preceding proof gives an independent four-set for every signing on every ambient rectangle K3,3. The same argument for m=2 has no proper-inclusion pairs. This is not a numerical search proof.

Let a=alpha(H)>3 and d(r) be the deletion-cost lower bound of MixedLabelRankPools.md. Put K=P union Q and Z=N_H[K] union Y. If
    |Z union X| < d(4),
then no signed augmented split is safe: the four-set just constructed, followed by the mixed local extension with all split vertices in the pool, gives an independent set of size >a. In the constant-row case there is no need to include X in the deletion pool, since the witness has only one split label. In the uncovered-column case with mixed labels, at most one selected split copy has the minority label. Choose the majority label i for the independent complement. The entire extra incompatibility penalty is then attributable to this one minority copy (x,1-i): for any exterior z at which c(x,z)=1-i, every remaining split neighbor v of z with c(v,z)=i is compatible. Thus a sufficient bound is
    |Z| + |X-Z| - max_z |{ v in X-Z : vz in E(H), c(v,z)=i }| < d(4),
where z ranges over exterior neighbors of the minority copy (the maximum may be taken as zero if this set is empty). More exactly, count the union of these signed-neighbor sets instead of the maximum. No assumption about occupancy is involved.

## Connected strict example

Take H on eight vertices, with P={0,1,2}, Q={3,4,5}, all nine edges of K3,3, and two further edges 0--6 and 6--7. Put X=P, Y empty. This is connected, bipartite, rank a=4. Its balanced bipartition has four vertices on each side, so deleting s vertices reduces rank by at most floor(s/2). Conversely, deleting both 6 and 7 and then r-1 vertices from each of P,Q leaves rank 4-r for 1<=r<=4. Thus d(r)=2r exactly. The closed pool of K=P union Q has seven vertices, less than d(4)=8. The four-set from K3,3 can be joined with vertex 7, which has no neighbors among its copies or exterior vertices, and hence every signing raises rank.

Every crossing edge of this graph has closed neighborhood of size at least six. Every C4 alternating between X and the exterior is contained in K3,3 and has closed neighborhood of size at least six, equal to or greater than d(3)=6. Thus neither the single-edge lock nor the previous C4 lock applies. The full family of low-cost uniform capacity cuts also passes. To see this, for an induced bipartite pool with sides P' subset P and independent exterior Q', if it has an edge then its closed pool costs at least six, so a strict lock requires rank three and closed pool size at most seven. If Q' contains 7 and the pool has an edge, the closed pool includes all eight vertices (an edge of K3,3, or 0--6 which is incompatible with 7 in Q'). If Q' contains 6 and a crossing K3,3 edge, again the closed pool is all eight. If the only edge is 0--6, rank three with Q'={6} requires P'=P and costs eight; adding any vertex of Q creates crossing K3,3 edges. So any locked positive-edge pool is a K_{s,t} inside K3,3 with max(s,t)=3 and min(s,t)>=1. Such a graph has two edge-disjoint maximum matchings: match the smaller side to distinct cyclic shifts of the larger side. Edge-free pools satisfy all cuts trivially. This proves strictness over the preceding uniform-capacity family, not just an isolated rectangle.

The companion finite audit explicitly enumerates all induced ranks and 1024 signings of this graph; it also checks all locked uniform pools and all capacity cuts. The mathematical proof above does not depend on those computations.

## K4,4 can be safe, and arbitrarily large squares can be safe

For the pure K4,4 take row sets (columns numbered 1..4)
    A_1={1}, A_2={2}, A_3={1,3}, A_4={1,2,4}.
There are no constant rows. For U a singleton all four rows are eligible, and at least one inclusion edge is present: for columns 1,2,3,4 use respectively the proper inclusions A_2 subset A_4, A_1 subset A_4, A_1 subset A_3, A_1 subset A_4. Hence the rank with such U is <=4. For |U|>=2 the number of eligible rows is at most 4-|U| except U={2,4}, for which three rows are eligible but A_1 subset A_4 supplies an edge, giving rank <=4 there too. To check the eligibility assertion directly, the eligible counts for pairs 12,13,14,23,24,34 are 1,2,2,1,3,2; for triples 123,124,134,234 they are 0,1,1,1; for the full set it is zero. For U empty the fiber edges give rank four. Thus alpha(F_c)=4.

Cloning each of the four row and four column types t times, with all bits inherited from its types, produces a signing of K_{4t,4t}. The augmented graph is exactly the t-fold independent blowup of the twelve-vertex construction: copy adjacency is still determined by inclusion of signed-neighborhood types. Any independent set projects to an independent set of the small graph and uses at most t clones per type. Therefore its rank is exactly 4t. This shows the universal small-square obstruction cannot be generalized to all balanced rectangles by increasing their size.

## Scope and next step

The row-inclusion and K3,3 theorems, strict connected example, and unbounded safe-square family are mathematical proofs. The finite audit checks all 16, 512, and 65536 square signings at orders 2, 3, 4 by independent rank computations and records exact finite histograms. The companion Lean module is a candidate kernel formalization of the small-square witness and its deletion-cost application; strict pinned replay is required. No prize solution or asymptotic improvement is claimed. In particular no proof is known that genuine deletion-critical counterexamples contain a K3,3 with the required small closed pool. Large bicliques alone cannot supply such a theorem. Further work should either exploit the signed row-inclusion restrictions in a macroscopic family of interacting pools or find a surgery not relying on a universal balanced-biclique lock.
