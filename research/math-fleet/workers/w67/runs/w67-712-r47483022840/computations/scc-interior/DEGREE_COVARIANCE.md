# Degree covariance and the two-sided row variance

Use the weighted neighbourhood distances s_ij from FOURTH_MOMENT.md. On the part of mass A write S_A=Σp_i p_j s_ij, H_A=Σp_i p_j s_ij² and ū_A=Σ_A p_i U_i/A. Put V_A=AΣ_Ap_i(U_i−ū_A)², and let K_A=Σp_i p_j(U_i−ū_A)s_ij. Define B-side quantities symmetrically. Let d=ū_A/B, the proportion of total weighted incidence oriented A→B.

For any finite weighted bipartite tournament,

    K_A+K_B = (1−2d)(V_A−V_B).

To see this put f_i=U_i−ū_A and g_j=U_j−ū_B. The row first-moment identity for s_ij gives K_A=Σ_{i→j}p_i p_j f_i(2U_j−A), because the omitted constant is multiplied by the zero weighted sum of f. Thus K_A=2Σ_{i→j}p_i p_j f_i g_j+(2ū_B−A)V_A/A. Here Σ_{i→j}p_i p_j f_i=Σ_Ap_i f_i U_i=V_A/A. Adding the opposite orientation makes the centered cross product vanish. Finally ū_B/A=1−d. This proof uses no assumptions about stationarity, signs of excess or marks.

For 0<w<1 the two row squares therefore satisfy the explicit strengthening

    w(H_A−S_A²/A²)+(1−w)(H_B−S_B²/B²)
        ≥ 2(1−2d)²(V_A−V_B)² / [V_A/w+V_B/(1−w)]

when the denominator is positive. To prove it, use degree slopes ξ/w and ξ/(1−w) in the two response regressions, then maximize 4ξ(K_A+K_B)−2ξ²[V_A/w+V_B/(1−w)]. For zero variance the unoptimized expression is identically zero.

At any positive threshold, write V_A^r=A D_A−Z_A² and use the residual notation of EXCESS_PAIR_PROJECTION.md. The mixed regressor covariance Γ_A=AΣp_i r_i U_i−Z_AΣp_i U_i equals −V_A^r−Z_A T_A. This follows from r_i e_i=0 and U_i=t+e_i−r_i. If residual slopes u_A,u_B have already been used, adding the paired degree slopes gains at least

    4ξ[(1−2d)(V_A−V_B)−u_A Γ_A−u_B Γ_B]
          −2ξ²[V_A/w+V_B/(1−w)]

above that residual projection. It preserves its selected outgoing-path charge coefficient. In particular the extra term can be optimized even when d=1/2 and only the mixed variance contributes. This expresses the two-regressor operation without any orientation-specific excess terms.

Run `node verify_degree_covariance.mjs`. On 16,400 weighted instances it checks the cleared covariance identity, the optimized equal-pool lower bound, both mixed variance identities and 196,800 signed mixed regressions. The pure degree correction is strictly positive on 14,230 instances.
