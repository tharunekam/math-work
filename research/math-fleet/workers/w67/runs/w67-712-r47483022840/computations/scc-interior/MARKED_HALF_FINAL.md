# Two marked weights above one half are impossible with three B marks

In the finite positive support-minimal stationary K=8 reduction, suppose exactly three B vertices are marked by the generic subsequence. Then at most one of the three has weight strictly greater than one half. This is a native certificate of the weighted subproblem. It does not settle the case with a heavy unmarked B vertex or the registered density theorem.

If two marked weights exceed one half, call the smaller x and the larger y. The previous 6/11 result and comparability force x≤6/11, y≥5x/3>5/6. Use the notation and deductions from COMMON_SOURCE_HALF.md and HEAVY_MAXIMUM_LABELS.md. Of the 130 possible (support, marked subset) pairs in unequalShapes(), the 72 with zero or one unmarked A label are excluded in MARKED_HALF_UNMARKED_COUNT.md. Four more with no A label 1 are excluded in COMMON_SOURCE_HALF.md. The verifier here checks each of the remaining 54 possibilities.

The strengthened constraints use B≤3k/4+3/11, A>1+22/(33k−32), wx≤1/4, A<3/2 and w>A−1. The four inequalities and the property every B vertex except x,y points to w are derived in COMMON_SOURCE_HALF.md. If 1 is marked and 5 exists unmarked, the only nonzero residual A predecessor of y is label 1. This gives the sharper r_x,r_y≤2(1−y−c). Labels 1,2,w cannot supply an outgoing maximum above 27/16. Such a maximum must lie on A. If a maximum receives y, it obeys wy≤1/4.

For every unmarked row v receiving y, all its targets other than x point to w. The square v→d→w→y→v supplies a fresh charge of at least wp_d at v or y: the face {v,w,y} cannot occur because 8y>3(x+y+c), and y>w. Deduct the previously forced xY marginal at every v of label 2 or 6. The verifier therefore bounds its complete outgoing mass using

    8w(U_v−x·1_{v→x}) ≤ 6I_v+6I_y−3r_y²−8xY·1_{v∈X}.

A maximum of label 5 must select {v,w,x} by HEAVY_MAXIMUM_LABELS.md. Because this face differs from the old exclusive rectangle, the respective x, w and v budgets must all accommodate its additional charges. Their three necessary inequalities appear explicitly in missingCaps. In each real box all divisors used for these cuts have positive lower bounds, and each bound is rounded outwards.

Run `node verify_marked_half_final.mjs` and compare its output to marked_half_final_receipt.json. The two integer grids use thresholds 720 and 660. The first traverses square-cover clauses directly; the second independently precomputes and combines minimal covers by B pair. Both cover all 54 models in 76822 and 60654 nodes. Every model has exactly (nodes+1)/2 closed leaves. The final largest model (support 127, marked mask 103) takes 39,181 and 26,963 nodes respectively. The separately pinned 72 and four earlier cases establish the full 130-model claim.
