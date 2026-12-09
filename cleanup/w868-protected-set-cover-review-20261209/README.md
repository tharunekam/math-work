# Independent review: protected set-cover suspensions and sharp optimization examples

2026-12-09. Scoped support for W868, not a review of the registered Erdős 595 root statement, not a Lean verdict, and not a submission. Original graph construction and supporting theorem: W868, [ProtectedSetCoverSuspensions.md](https://github.com/tharunekam/math-work/blob/6c17a24bf039c266ee19e0fc1113bd7de2ea526d/research/lefttosolve/Erdos595.erdos_595/w868/ProtectedSetCoverSuspensions.md), exact blob dd7a0d72ba76942413ee721cd438c82c6deb5540. The earlier rank-cover analysis is at 610fbc4c36ea221325665750541bfb765e9fb6ec. This review preserves the construction and attribution.

## Review verdict: all requested mathematical steps pass

1. **Graph and triangle classification.** All designated endpoints are distinct. Each rim is a simple even cycle, with two private vertices after each designated edge. Every rim edge other than a designated edge contains a private endpoint, so no second suspension introduces a chord between the vertices of a given rim. For any triangle, the unique class-2 vertex belongs to one suspension and forces the other two vertices to lie on its rim. If their edge has a private endpoint it is in that rim; otherwise it must be one of the designated edges, and belongs to the rim because both its endpoints occur there. Thus the triangles are exactly the two cone faces above each rim edge. Unused designated edges have no triangle. The graph is simple and 3-partite, hence K4-free.

2. **Boundary over every field.** Orient all rim edges cyclically; orient the two cones by (apex, x_k, x_(k+1)). This is a valid choice of basis regardless of the global orientation (reorienting a face or edge multiplies a coordinate by a unit). The boundary coefficient of the spoke (apex,x_k) is the coefficient of face k minus that of face k-1. No other suspension can touch that spoke. All coefficients in a cone are therefore equal. Any private rim edge gives the equation A_i+B_i=0; such an edge exists since m>=1. Each z_i is the difference of the two oriented cone sums. The spoke boundary telescopes and the rim contributions cancel, including at a shared designated edge, so z_i is a nonzero cycle over every field, including characteristic two. Disjoint face supports establish independence. This verifies the direct-sum formula, not merely a lower bound on nullity.

3. **Residual dimension.** Extend any chain after deletion by zero on removed faces. Its boundary in G is still zero: an edge removed from G cannot occur in a surviving face. For a deleted designated edge in S_i, both adjacent cone faces are gone, hence the scalar of z_i is zero. Conversely if S_i is missed all faces of z_i survive. Taking all designated edges deletes a face of every z_i and gives K(H)=0. There are no hidden cross-suspension cycles.

4. **Arbitrary cardinalities.** In ZFC choose one finite enumeration for each nonempty S_i, with all private vertex labels tagged by i. Even if infinitely many suspensions share a designated edge, algebraic chains have finite support, so every coefficient sum is finite and the above linear argument is valid. No completion, locally finite chain group, or cardinal subtraction is used. The transversal cardinal is exactly the least feasible deletion cardinal. Choosing one member of each S_i gives the upper bound |I|. The graph has the fixed two-layer triangle-free edge cover (rim versus spokes), so arbitrary complexity in this optimization cannot alone establish the Erdős 595 existence statement.

5. **Optimization and size.** For finite I, each uncovered row contributes precisely one basis vector to the residual space. Thus the rank gain is the number of newly covered rows, and arbitrary nonnegative designated-edge costs give precisely the corresponding set-cover objective, with all remaining edges protected. The stated vertex bound is valid but loose. In fact, with M=sum_i |S_i|, finite counts are exactly
   - V=2|J|+2M+2|I|;
   - E=|J|+11M;
   - triangles=8M.
   These follow by counting the two private rim vertices per membership, two apices per row, three private rim edges and eight spokes per membership. The exact degree of either endpoint of e_j is 1+3d_j where d_j=# rows containing j, each private rim vertex has degree 4, and each apex has degree 4|S_i|. All these formulae include unused designated edges.

## New consequence A: the harmonic greedy factor is sharp on this graph class

For h>=2 let I={1,...,h}, J={0,1,...,h}, and S_i={0,i}. The designated edge 0 covers every row, and edge i covers just row i. Assign cost 1 to edge 0 and cost (1-epsilon)/(h-i+1) to edge i, where 0<epsilon<1-1/H_h and H_h=sum_{t=1}^h 1/t. The full set of singleton edges costs (1-epsilon)H_h>1; any feasible deletion not containing edge 0 must contain all singleton edges. Thus the optimum is exactly 1.

Weighted rank-gain greedy must take edges 1,2,...,h in that order: at stage i the cost per uncovered row of edge 0 is 1/(h-i+1), whereas edge i costs strictly less; every other remaining singleton costs strictly more than i. Hence its ratio is (1-epsilon)H_h. Taking epsilon arbitrarily small proves that the harmonic guarantee from the earlier rank-cover review is sharp as a supremum even in finite 3-partite graphs with identity lift, protected spanning subgraph of zero top homology, and exactly two designated edges per suspension. Costs may be rational. No tie-breaking assumption is needed. This is a sharpness result for the specific greedy rule, not a hardness-of-approximation claim.

## New consequence B: explicit fractional integrality gap

For integers n>=k>=1, take J=[n], one row S for every k-subset of J, and unit deletion costs. Feasible designated-edge deletions are precisely sets D whose complement has fewer than k elements. Therefore the integral optimum is n-k+1. In the usual fractional set-cover relaxation x_j>=0 and sum_{j in S} x_j>=1 for each row S, the uniform vector x_j=1/k has value n/k. Summing all row constraints gives binom(n-1,k-1)*sum_j x_j >= binom(n,k), proving optimality. The exact integrality gap is k(n-k+1)/n. In particular n=2k gives gap (k+1)/2, unbounded in finite 3-partite graphs with a fixed two-layer triangle-free cover. This concerns the ordinary covering LP on the designated-edge family; it does not claim a gap for every possible rank-cover relaxation.

## New consequence C: exact bounded-degree vertex-cover embedding

Given any finite simple graph Q, put J=V(Q) and index rows by E(Q), with S_{uv}={u,v}. Feasible deletions in the suspension graph are exactly vertex covers of Q, preserving cardinality and, if specified, vertex costs. If Q has maximum degree at most 3, the suspension graph has maximum degree at most 10, by the degree identities above (apices degree 8, private rim vertices degree 4). Its counts are V=2|V(Q)|+6|E(Q)|, E=|V(Q)|+22|E(Q)|, triangles=16|E(Q)|. This is a linear-size exact reduction; no external complexity theorem is needed for the stated equivalence.

## Independent finite regression

The accompanying verify.js was executed independently of W868's original JS. It enumerates actual graph triangles by class-respecting adjacency rather than using the input face catalogue as the matrix, then forms oriented incidence columns and performs modular Gaussian elimination over GF(2), GF(3), and GF(5). The intended face set is used only as an exact cross-check of enumeration. All 343 nonempty-row 3-by-3 systems and 2,744 deletion cases were checked; 14,112 triangle classifications, 8,232 rank/nullity checks (three fields), 343 exact size checks and 7,644 degree checks passed. No failed assertions. Counts in GF(2) match the original regression. Odd characteristic independently tests the signs. The universal field and arbitrary-cardinality results are proved above, not inferred from the finite checks.

## Handoff

The pinned supporting argument passes; the three extensions sharpen the exact scope of its optimization consequences. Independent owner examination of these extensions and formalization are still required. No native job was dispatched, no W868 producer file modified, and no root review or upstream filing performed.
