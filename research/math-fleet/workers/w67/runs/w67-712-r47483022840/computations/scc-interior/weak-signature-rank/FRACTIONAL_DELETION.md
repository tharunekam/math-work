# Fractional root weights in the flexible deletion inequality

In FLEXIBLE_DELETION.md the root set can be replaced by arbitrary numbers \(q_v\in[0,p_v]\) on A, not all zero. A roots' old weight \(p_v\) is split into removed mass \(q_v\) and retained mass \(p_v-q_v\). Use
\[
 P_b=\sum_{b\to v}q_v,\quad C_{bz}=\sum_{z\to v\to b}q_v,\quad
 W_{bz}=\sum_{b\to w\to z}(p_w-q_w),\quad D_X=\sum_vq_vr_v^2 .
\]
Keep all definitions of \(K_b,F_{bz},T_z\) and the arbitrary anchor set \(O\) of mass \(s\ge1\). The right-hand side of (1) in FLEXIBLE_DELETION.md bounds the actual change in score upon deducting \(q_v\) from A and choosing independently the cheaper column status. In the degree-only bound replace \(p(X)\) by \(\sum q_v\).

To see this, split each A vertex into two twins and expand each selected face into its color-respecting copies. No alternating square can use two distinct twins of the same original: their incidences on B coincide. All genuine copies of an original square have a selected face. Summation over copies preserves \(D,M\) by linearity in the mass of each distinct atom within a face. The integral-root proof now applies on the expanded graph, and its result is evaluated on the original graph with the stated adjusted weights. If some \(q_v=p_v\), or there is an optimal choice that deletes at least one B vertex, the resulting *original* positive support is strictly smaller and the original gap \(\Delta=1-S\) is a lower bound on the score change. Otherwise, at a least-total-mass minimizer on the fixed orientation and cover, the change is still strictly positive. Its total mass is smaller, its retained mass is at least \(s\ge1\), and equality in score would contradict the secondary minimum. This explains both possible left-hand sides without imposing a binary grouping requirement.

The direct arithmetic replay evaluates the score on the *unsplit* graph before and after its exact rational root reductions, including 393,664 partially removed root choices and 241,886 same-positive-support results. Run node verify_fractional_deletion.mjs.
