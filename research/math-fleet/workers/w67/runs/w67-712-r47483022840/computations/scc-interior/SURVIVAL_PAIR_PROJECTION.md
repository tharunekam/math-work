# A second-moment projection of minimum-pair mass

For a finite weighted list x_i∈[0,H] with H>0 put m=Σp_i, T=Σp_i x_i and E=Σp_i x_i². Then

    Σ_{i,j}p_i p_j min(x_i,x_j) ≥ T²/H + 3(HT−E)²/H³.

Indeed let f(s)=Σ_{x_i>s}p_i on 0≤s≤H. Its integral is T, its first moment is E/2, and ∫ f² is the left side. The functions 1 and s−H/2 are orthogonal, with squared norms H and H³/12. The squared norm of the projection of f onto their span gives the assertion. Equivalently, integrating the square of f(s)−T/H−6(E−HT)(s−H/2)/H³ gives exactly the remaining nonnegative gap. The coefficient 3 is sharp: for the uniform distribution on the whole interval the survival function is affine and equality holds. Finite equally spaced approximations approach the same ratio.

Consequently in a part of mass A, residual r≤R>0 and excess e≤H=B−1 at unit threshold, write T,Z,E,D for their first and second moments, W=HT−E. Because the signed degree U−1=e−r, the absolute difference sum over unordered pairs splits into its two sign groups. For each nonnegative x list, this sum equals mT−Σ_{i,j}p_i p_j min(x_i,x_j). Therefore

    G_A ≤ A(T+Z)−T²/H−3W²/H³−Z²/R−3(R Z−D)²/R³.

This bound uses only rational operations and the cap inequalities, in all finite support sizes. It complements the arbitrary clipped-quantile prices of GINI_SQUARE_COVER.md. It turns the exact identity 2C_A=S_B−G_A into a convex quadratic lower bound on the minimum pure AAB cover cost.

## Sharing the two residual completion budgets

In the stationary normalization put m_a=8M_AAB, m_b=8M_ABB. Let Q_a,Q_b be the sums of products over the selected faces of the respective types multiplied by their actual completion masses. Write L=6 Z_A Z_B−3(D_A²/Z_A+D_B²/Z_B); assume Z_A,Z_B>0 as holds at a violation. Then

    (8Q_a−(B−1)m_a)_+ + (8Q_b−(A−1)m_b)_+ ≤ L.

For AAB faces the source lies in A and its possible completing mass is at most B−1+r_source. Thus the first positive part is at most 8Σ_A p_i r_i M_i, where M_i is the full incident marginal. Likewise the second is at most its B counterpart. The exact sum of these two marginal charges is 6Z_A Z_B−3Σ_i p_i r_i³ by vertex stationarity and oriented pair counting. Weighted Cauchy on each part gives the stated upper bound. In addition 8Q_a≤Bm_a and 8Q_b≤A m_b by their opposite support masses.

For arbitrary rational s_A≥0, the pure conversion inequality and W_pair,A≤A²/2 imply

    (16/A²)[2s_A(C_A−m_a/8)−s_A²] ≤ 8Q_b.

For a negative C_A−m_a/8 the left side is nonpositive, so this also covers that case. Substitute any valid lower estimate for C_A. Combine its part-swapped inequality using any two nonnegative multipliers. For any 0≤k_A'≤k_A and 0≤k_B'≤k_B one can replace the separated upper price k_A A m_b+k_B B m_a by

    (k_A A−k_A')m_b+(k_B B−k_B')m_a+max(k_A',k_B')L.

Indeed split k_A8Q_b and k_B8Q_a at k_A',k_B' and use the preceding shared-positive-part bound. Substituting the survival moment lower C_A and C_B and the two explicit stationary m_a,m_b identities preserves two-variable quadratic optimization on each part. With X=D−W, the only added cross term arises from −W²; the D,W rectangle admits both an interior stationary candidate and the four elementary quadratic edge maxima.

Run `node verify_survival_pair_projection.mjs`. Exact integer finite-list and pooled-price tests accompany the support-independent argument. The companion Gini verifier supplies the directed-square checks. A floating discovery of stricter outer mass bounds requires full rational replay before changing a numerical conclusion.
