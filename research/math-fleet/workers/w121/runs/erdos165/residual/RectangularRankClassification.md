# Exact optimal rank of every pure complete bipartite rectangle

W121 generation 28. Auxiliary finite mathematical theorem extending the balanced-square result in BalancedRectangleLocks.md; not the Erdős 165 root, a new asymptotic coefficient, or a literature-priority claim.

Let H=K_{p,q}, with p split vertices P and q exterior vertices Q. Use the edgewise cross-augmented split from CrossAugmentedSplitting.md. Each row i of the signing is a subset A_i of Q, indicating label 1. A row contributes at most one selected copy because its fiber is an edge. An independent set with exterior part U and selected row set S has rank |U|+|S|. Every selected row's label must avoid U. An opposite-label pair of selected rows must have a common exterior vertex carrying both chosen labels; equivalently the selected 1-row i and 0-row k must satisfy A_i not subset A_k.

**Theorem.** For all nonnegative p,q, the minimum of alpha(F_c) over all signings is
    max(p,q)+1   if p=q in {1,2,3},
    max(p,q)     otherwise.
The same upper bounds in the two strictly rectangular cases can be obtained on the local rectangle in an arbitrary ambient triangle-free graph, when the signing is freely chosen on the incident edges of its rows. There is no assertion that those local signings preserve the rank of the entire ambient graph.

Lower bound: every signing has all p copies of any fixed label independent and all q exterior vertices independent. When p=q in {1,2,3}, the constant-row or uncovered-column argument of BalancedRectangleLocks gives the stronger lower bound p+1 in every ambient rectangle.

## 1. More columns than rows: p<q

Number columns 0,...,q-1 and rows 0,...,p-1. Set A_i={i}, with distinct assigned columns. If |U|<=1, the rank is at most p+1<=q. If |U|>=2, every row whose assigned column belongs to U is ineligible, since both labels see U. The set of selected rows, identified with their assigned columns, is disjoint from U. Thus |S|+|U|<=q. This construction ignores all copy-copy edges, so no other exterior witness can invalidate the bound. If p=q instead, the same argument gives the upper bound p+1. It matches the lower bound for the three exceptional squares.

## 2. More rows than columns: p>q

If q=0, the local graph on the copies is bipartite with p fiber edges; its rank is p. Otherwise choose two rows r_0,r_1 with A_{r_0}=empty and A_{r_1}=Q. For the next q-1 rows take distinct singleton row sets {j} for j=0,...,q-2. This uses q+1<=p rows. Remaining rows are arbitrary.

For U empty, the p fiber edges bound rank by p. For nonempty U, if both constant rows were selected they would have labels 1 and 0 respectively. Those copies have disjoint exterior neighborhoods and are adjacent. So at least one constant row is missing. If |U|=1, this already proves |S|+|U|<=p. If |U|>=2, each j in U other than the last column q-1 forces its assigned singleton row to be missing. These are distinct rows and different from the missing constant row. There are at least |U|-1 of them. In total at least |U| rows are missing, so the rank is at most p.

The ambient claim follows by assigning the two constant rows their respective constant values on ALL their incident exterior edges, not just on Q. The two copies selected to avoid nonempty U then have empty exterior neighborhoods, so their edge survives any ambient extension. Singleton-row ineligibility depends only on the rectangle. This gives a local construction, not a globally feasible signing under a deletion-critical degree quota.

## 3. Balanced squares

For p=q>=4 use the explicit all-order template of BalancedRectangleLocks.md, whose missing-row argument proves rank at most p. The empty square is trivial. This completes the stated optimum. In particular an arbitrarily large *asymmetric* complete rectangle, even one differing in side size by only one, cannot yield a universal local rank-increase theorem. Small balanced squares are the exact exceptions among pure rectangles.

## 4. Consequence for deletion-critical investigations

A safe global split may forbid the local templates. For example, writing b=d(1)-|Y|-1, the uniform-layer bound of RobustLocalRankLocks.md requires at least b surviving signed neighbors of each label at every split row. If b>0, the globally constant rows used in the p>q template are forbidden. More generally for a complete rectangle P,Q with p>=q>0, if all actual surviving signed row weights on Q coincide (regardless of ambient neighbors), then every column is uncovered by the proper-inclusion differences. At any fixed u in Q, choose each row's opposite copy; two opposite-label selected rows admit a witness in Q because equally-sized row sets cannot properly contain one another. Hence p+1 independent vertices exist on the local rectangle, and the MixedLabelRankPools all-split-in-pool extension applies whenever p<a and |N_H[P union Q] union Y union X|<d(p+1). This is an ambient obstruction conditional on actual rank and degree quotas. The equality-of-weights observation is already present for squares in the preceding checkpoint, and is not claimed as new on its own.

An especially transparent forced-equality case is a common full surviving neighborhood Q of size 2b: the two uniform-layer quota bounds force exactly b neighbors of each color on every row. If the resulting closed-pool cost is below d(p+1), the split is impossible. We do not know that a rank-extremal/deletion-critical sequence must have such a rectangle, and do not claim any asymptotic improvement.

## Verification scope

The direct constructions above are mathematical proofs, not searches. The companion independent finite audit explicitly builds the augmented adjacency matrix and compares rank to the row-set formula on small rectangles. The standalone Lean candidate proves the two asymmetric missing-row constructions in the exact finite row-selection model; a pinned strict replay is required before claiming kernel verification. The balanced large-square construction and full ambient-to-rank translation remain mathematical arguments. No official root submission is appropriate.
