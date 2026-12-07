# Quantitative comparison for real band assignments

Let P be the permanent of a symmetric n-by-n zero-diagonal Toeplitz matrix with positive off-diagonal weights, n≥3. Take two band vectors u and v of the same total weight. Suppose every prefix surplus D_d=sum_{j≤d}(v_j−u_j) is nonnegative. Put W=max entries of the two endpoint vectors, ω=min entries, K=W/ω, and β=max of every ratio between consecutive entries in either endpoint, including reverse ratios. Define

    c_d = n−d−β(n−d−1),           1≤d≤n−2.
    S = sum_d D_d (max(c_d,0) − K² max(−c_d,0)).

If S≥0 then

    log P(v) − log P(u) ≥ 2 S / [(n−1) W K²].                           (1)

When every active c_d≥0 the expression for S reduces to sum D_d c_d. For strictly positive S this is a strict comparison.

## Proof

All neighboring ratios on a segment from u to v stay ≤β because the corresponding inequalities are linear. At a point on the segment let m and M be the smallest and largest of the off-diagonal permanent cofactors. The single-edge bijection from proof.md works for columns at *any* distinct positions v,w, with arbitrary edge lengths. In the good case only u'→w changes to u'→v. In the other case v→w reverses without changing its weight, and w→b changes to v→b. Thus a change in one hole of an off-diagonal minor costs a factor at most K. Changing both holes costs at most K²: for C(i,j) and C(k,l), go by C(i,l) if i≠l, otherwise go by C(k,j) when k≠j. In the remaining case the target is the transpose and the minors are equal. Hence M≤K²m. Expanding any row gives P≤(n−1)WM≤(n−1)WK²m.

The one-edge inequality in proof.md implies

    g_d−g_{d+1} ≥ [1−β(n−d−1)/(n−d)] g_d.

Here g_d lies between 2(n−d)m and 2(n−d)M. Bound the positive part by the lower endpoint and the negative part by the upper endpoint. This gives g_d−g_{d+1}≥2m[max(c_d,0)−K² max(−c_d,0)]. Along the segment, differentiation and finite summation by parts give dP/dt=sum D_d(g_d−g_{d+1})≥2m S. For S≥0 the row bound gives d log P/dt≥2S/[(n−1)WK²]. Integration proves (1).

## The entire convex hull

Let increasing positive s_1≤…≤s_{n−1} have spread K=s_{n−1}/s_1. For any v in the real convex hull of the permutations of s, its first d coordinates sum to at least the first d of s. Take u=s and β≤K. If K<(n−1)/(n−2), (1) gives

    log(P(v)/P(s)) ≥ 2[(n−1)−K(n−2)] sum_d D_d / [(n−1)s_{n−1}K²].

The right-hand side is positive whenever v differs from s. Thus the increasing assignment uniquely minimizes on the entire real permutahedron in this range, in every n≥3. The weak spread bound gives minimality. This conclusion for fractional assignments does not follow from the comparison of the vertices alone since the permanent is not linear along permuted band coordinates. A separate large-order research argument for the full integer-weight permutahedron is archived next to this work; its assumptions and cutoff differ. No all-orders registered proof is claimed.
