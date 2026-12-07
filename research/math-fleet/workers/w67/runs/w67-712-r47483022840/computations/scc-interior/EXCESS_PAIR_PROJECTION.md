# Endpoint excess gives a second covariance with the outgoing completion charges

Let A and B be the part masses of a positively weighted bipartite tournament at threshold one. Use s_ij, S=Σp_i p_j s_ij and S₂=Σp_i p_j s_ij² on A as in RESIDUAL_PAIR_PROJECTION.md. Set e_i=(U_i−1)_+, r_i=(1−U_i)_+, T_A=Σp_i e_i, E_A=Σp_i e_i², Z_A=Σp_i r_i, D_A=Σp_i r_i². The endpoint excess covariance is K_A^e=Σp_i p_j e_i s_ij−T_A S/A. Define L_B^e=Σ_{i→j, i∈A,j∈B}p_i p_j e_i e_j. Recall J_A=Σ_{j→i}p_i p_j e_i r_j and W_B=Σ_B p_j e_j(A−U_j).

For arbitrary finite supports and any orientation,

    K_A^e = (A−2)[T_A(T_A−Z_A)/A−E_A]
              +(2T_A/A)(D_B−Z_B−W_B)+2L_B^e+2J_A.

To verify this, for each row i use Σ_j p_j s_ij=Σ_{v∈B}p_v(A−U_v)+Σ_{i→v}p_v(2U_v−A). Summing with weights p_i e_i gives T_A(A+T_A−Z_A)+(2−A)(T_A+E_A)+2L_B^e−2(T_A Z_B−J_A). Here the last bracket counts the arcs from excessive A to residual B; reversing the fixed bipartite comparison accounts for J_A. Substitute S/A=2(L_A+W_B/A) using the fourth-moment row identity and simplify.

Since L_A^e+L_B^e=T_A T_B, the two covariances eliminate all orientation-specific double-excess terms:

    K_A^e+K_B^e = 2(J_A+J_B)+2T_A T_B
      +(A−2)[T_A(T_A−Z_A)/A−E_A]+(B−2)[T_B(T_B−Z_B)/B−E_B]
      +(2T_A/A)(D_B−Z_B−W_B)+(2T_B/B)(D_A−Z_A−W_A).

This gives the same coefficient of the outgoing path charges as the residual covariance in POOLED_COVARIANCE.md. The centered within-part variance of residual and excess has mixed entry −Z_A T_A, because r_i e_i=0 for every i. Thus for arbitrary signed u,v,

    S₂ ≥ S²/A² +4u K_A^r+4v K_A^e
          −2u²(A D_A−Z_A²)−2v²(A E_A−T_A²)+4uv Z_A T_A.

It follows by expanding the weighted square after subtracting the predictor u(r_i+r_j−2Z_A/A)+v(e_i+e_j−2T_A/A). Pool the rows with weights w and 1−w. Using slopes (3δ_r,3δ_e)/(4w) and (3δ_r,3δ_e)/[4(1−w)] leaves the outgoing J coefficient 6(λ−δ_r−δ_e) in the combined stationary estimate. Both δ parameters may be signed, provided subsequent upper-bound steps respect the sign of the remaining coefficient and adjusted excess costs. In particular δ_r+δ_e=λ cancels that charge exactly. Every occurrence of E_A can be replaced by (B−1)T_A−W_A and likewise for B.

Run `node verify_excess_pair_projection.mjs`. It checks 16,400 weighted graph and threshold instances, both oriented excess covariances, their two-sided incidence identity and 524,800 signed-slope inequalities. The identities do not require stationarity. This note alone does not assert a stronger numerical stationary mass bound.
