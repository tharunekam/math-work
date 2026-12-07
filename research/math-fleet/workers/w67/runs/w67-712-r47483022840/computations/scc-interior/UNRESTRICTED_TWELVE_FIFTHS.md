# In every stationary counterexample one part has mass greater than twelve fifths

Consider an arbitrary finite positive support-minimal stationary counterexample to the normalized coefficient-eight missing-square inequality. Its part masses satisfy max(A,B)>12/5. Write A≥B. POOLED_ROW_MASS.md previously established A>7/3. If A≤12/5, the part-product bound (A−1)(B−1)>1/2 gives B>19/14.

Use all variables and the incoming and outgoing interpolated cover estimate from THREE_MARK_INCOMING_MASS.md. The support-size-independent proof here sets m_A=m_B=1. Set V_i=(part mass)D_i−Z_i². Give the A and B lower bounds weights w and 1−w. For δ∈[0,λ] apply the endpoint residual projection on both parts with slopes 3δ/(4w) and 3δ/[4(1−w)] as in POOLED_COVARIANCE.md. Every parameter point must satisfy the previous pooled upper bound subject to the following explicit changes.

* The linear W_A cost is decreased by 6δZ_B/B, and the linear W_B cost by 6δZ_A/A. Test only choices for which both remaining costs are positive. The η and quadratic excess charges use these reduced coefficients.
* Price the two incoming variance inequalities with 6(λ−δ)J rather than 6λJ. The numerator of each Young allowance changes from 9λ² to 9(λ−δ)².
* In the remaining upper expression add −3δG+(9δ²/8)[V_A/w+V_B/(1−w)], where

      G=(A−2)[D_A+Z_A(T_A−Z_A)/A]+(B−2)[D_B+Z_B(T_B−Z_B)/B]
         +2(1−1/A−1/B)Z_AZ_B+2Z_A D_B/A+2Z_B D_A/B.

All these changes result from the exact identity for K_A+K_B in that note. In particular this argument incorporates arbitrarily many vertices of any masses and does not count signatures or use a bound on the number of marks.

For the separated quadratic in d_A=D_A/Z_A the new linear coefficient is changed, besides the modified Young price, by −3δ(A−2+2Z_B/B)+9δ² A/(8w). The B term uses the exchanged expression. The remaining new terms are −3δ times [(1−2/A)Z_A(T_A−Z_A)+(1−2/B)Z_B(T_B−Z_B)+2(1−1/A−1/B)Z_A Z_B], and −(9δ²/8)[Z_A²/w+Z_B²/(1−w)]. Endpoints of product intervals are used even when the factors change sign. In the cross term Z_AZ_B=Z²r(1−r) the concavity maximum of r(1−r) is used when its coefficient requires an upper bound.

The verifier combines all five row weights w=1/4,3/8,1/2,5/8,3/4 with the three price pairs (λ,δ)=(1/2,3/8),(1,1/4),(1/2,0). A floating best choice is only a suggestion; the actual comparison is a strict signed rational inequality. All boxes retain the full ranges for Z, r and t. The mass slabs cover [7/3,12/5]×[19/14,12/5] intersected with B≤A. In the slab with B≥47/20 and A≤71/30 the two intervals may both be restricted to [47/20,71/30]. In the last slab, B≥19/8 forces A≥19/8. These are the only pieces removed by the triangular mass ordering.

Run `node verify_unrestricted_twelve_fifths.mjs` beside unrestricted_twelve_fifths_trees.json and compare stdout with unrestricted_twelve_fifths_receipt.json. Every distinct parameter box is independently checked even when its subdivision pattern is shared in the compressed dictionary. The eight trees have 1,741,158 nodes and 870,583 leaves, of which 36,316 are empty. Maximum depth is 65. The statement is a necessary condition on stationary counterexamples, and does not establish the registered conjecture.
