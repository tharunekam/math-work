# Cancelling the outgoing path charges with the two residual covariances

Use the notation of RESIDUAL_PAIR_PROJECTION.md at threshold one. All-size row covariances K_A,K_B, variances V_A=A D_A−Z_A², V_B=B D_B−Z_B², satisfy the exact identity

    K_A+K_B = 2(J_A+J_B) + G
                −(2Z_B/B) W_A −(2Z_A/A) W_B,

    G = (A−2)[D_A+Z_A(T_A−Z_A)/A]
       +(B−2)[D_B+Z_B(T_B−Z_B)/B]
       +2(1−1/A−1/B)Z_A Z_B +2 Z_A D_B/A+2 Z_B D_A/B.

Indeed add the two preceding row covariance identities. The weighted mixed first moments on oriented edges satisfy F_A+F_B=Z_A Z_B. This identity holds for arbitrary positive weights, without stationarity.

Take the stationary cover bound interpolating outgoing and incoming path rules, with outgoing weight λ. Its positive charge is 6λ(J_A+J_B), and the other terms are c_A m_AAB+c_B m_ABB+(1−λ)(6Z_A Z_B−3C) from THREE_MARK_INCOMING_MASS.md. Use the full-pair row fourth-moment inequality with coefficient one on the mean square in each part. For 0<w<1 give the two lower bounds weights w and 1−w. In their residual projection choose slopes u_A=3δ/(4w), u_B=3δ/[4(1−w)], with 0≤δ≤λ. Compared with the unprojected pooled lower bound, the extra lower cost is

    3δ(K_A+K_B) − (9δ²/8)[V_A/w+V_B/(1−w)].

After moving it to the upper-bound side, the coefficients of J_A,J_B are exactly 6(λ−δ). The linear costs available on W_A and W_B, respectively, are reduced by 6δZ_B/B and 6δZ_A/A. The remaining upper shift is −3δG+(9δ²/8)[V_A/w+V_B/(1−w)]. Thus taking δ=λ cancels all outgoing charges without applying a Young inequality to J; an intermediate δ leaves a smaller amount to price in the earlier variance bound. Any use of the previous excess resource argument must verify that both adjusted linear costs are positive. The individual diagonal collision strengthening needs the distinct-pair projection if it is to be kept simultaneously. The full-pair proof here uses its uncorrected mean square in both parts.

Run `node verify_pooled_covariance.mjs`. It computes all quantities from each weighted orientation and verifies the cleared identity at five integer thresholds. The 16,400 tests include 4,165 strictly positive outgoing charges. This packet does not assert a new mass threshold from the adjustment alone.
