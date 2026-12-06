# Exact natural band derivatives from all one-deletion minors

For D_ij=|i−j| on n sites, let P=per D and C_ij=per D with row i and column j omitted. The coefficient of a perturbation of band d is B_d=2Σ_i C_{i,i+d}. This sweep computes all C_ij using O(n⁵) integer operations, versus O(n⁶) independent applications of path-distance-transfer.js. Its backward layers take O(n⁴) integer storage.

Use the same two colored open-slot states and layer transitions as path-distance-transfer.md. At the cut before site j, store the covector of all completions, obtained by applying the transposes of successive row and column layers in reverse. A regular forward prefix at i has equal numbers of processed rows and columns. Skip row i. Before each candidate column j, take the dot product of the current one-defect forward vector with the covector of the suffix starting at j+1. This omits column j and returns to the balanced sector. To continue to later candidates, instead process this column and the next row normally with the one-slot imbalance. The two sectors align because the surplus, rather than the count of processed sites, determines the number of pending columns. The second omission can only decrease future matching capacity, so pruning by all actually remaining sites in either sector is safe. Reflection and transpose fill the remaining entries. The backward layers are computed once. There are O(n²) forward layer applications, each with O(n³) states and at most four outgoing edges.

For a labeling f and δ_d=f(d)−d, the partial sums P_d=Σ_{k≤d}δ_k are nonnegative and sum to L/2, L=Σδ_d². Summation by parts gives
```
d/dt log per(D+t(A−D)) at t=0 = Σ_d (B_d−B_{d+1})P_d/P.
```
Thus n² min_d(B_d−B_{d+1})/(2P) is a uniform lower bound for the initial log slope in units L/n². Every stored integer bound is rounded down. This is a derivative at the natural endpoint; the actual permanent comparison at t=1 needs further control. There were 662 full/minor cross-checks against path-distance-transfer.js through order 12, and each order's output additionally checks every row Laplace expansion exactly.
