# The Gram cross trace pays for asymmetric degree covariances

Use the notation of DISTANCE_INTERACTION.md and DEGREE_COVARIANCE.md. Write w∈(0,1), W=1−w, P=AB and s=1−2d. For the two weighted row distances put J_i=H_i−S_i²/(part mass)² in this note. These are the total variances of the pair responses, without removing additive regressions.

For arbitrary positive weights and orientations, if V_A+V_B>0 then

    w J_A + W J_B ≥ 4(w V_A²+W V_B²)/P² + 4τ²/r
                   + 2s²(w V_A²+W V_B²)/(V_A+V_B).

If both variances vanish take the last term to be zero. Its numerator can be positive even when V_A=V_B, unlike the earlier additive degree covariance bound. The present formula charges the full degree-only additive regression and part of the interaction cross trace. A separately counted residual regression must first be made orthogonal to the degree regressor to retain it simultaneously.

Let f_i=U_i−ū_A, g_b=U_b−ū_B and L=Σ_{i→b} p_i q_b f_i g_b. The two directed sums over all edges sum to zero by centering. Thus the additive degree covariances are K_A=2L+sV_A and K_B=−2L−sV_B. Their optimal additive projections contribute 2K_A²/V_A and 2K_B²/V_B.

In the A row, the nonnegative cross term omitted in DISTANCE_INTERACTION.md is 8/B times Σ_b q_b(Σ_i p_i f_i h_ib)². The inner product of that conditional sum with g_b equals L, since all row, column and constant terms removed from X in double centering give zero in that product. Weighted Cauchy gives a lower bound 8L²/V_B. The B row contributes at least 8L²/V_A by the same argument, with the sign of L reversed before squaring.

Pooling these two additive and two cross charges gives
    8L²(1/V_A+1/V_B)+8sL+2s²(wV_A+WV_B).
Completing the square in L gives the displayed claim. If one variance is zero then L=0 and the other side's additive regression gives the same conclusion directly. The independent Gram degree and trace terms from the previous note are retained throughout.

As another consequence of DISTANCE_INTERACTION.md alone, putting v_i=V_i/P and C=Pd(1−d) gives v_A+v_B+τ=C. Weighted Cauchy yields
    4(w v_A²+W v_B²+τ²/r) ≥ 4C²/[r+1/w+1/W].
This support-dependent term is orthogonal to all additive endpoint information and needs no bound on the two variances.

Run `node verify_cross_degree_charge.mjs`. It directly checks the joint inequality on every 2×2, 2×3, 3×2, 3×3 and 3×4 orientation at five weight choices and three pooling weights, totaling 71,280 rational inequalities. Positive degree charges occur in 66,816 checks.
