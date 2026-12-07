# Retaining collision mass and endpoint covariance together

Use the notation of RESIDUAL_PAIR_PROJECTION.md. Take any finite positive part with mass A, at least two vertices, collision mass P=Σp_i², K=C−Z_A S/A and V=A D_A−Z_A². Every weighted bipartite tournament satisfies, for each u≥0,

    S₂ ≥ S²/A² + 4uK − 2u²V
           + [P/(A²−P)]·(S/A−2uZ_A)_+².

In particular u=0 recovers the full distinct-pair Jensen lower bound S²/(A²−P). For u>0 the residual covariance remains present while the diagonal gain depends only on P and Z_A; no second weighted moment of the marked weights is required.

To prove the assertion put f_ij=r_i+r_j−2Z_A/A and choose a constant c. Use the nonnegative sum of (s_ij−c−u f_ij)² on distinct pairs. The omitted diagonal has s_ii=0. Summing the expansion first over all pairs gives

    S₂ ≥ 2cS−A²c² + 4uK−2u²V + Σ_i p_i²[c+2u(r_i−Z_A/A)]².

Since all residuals and u are nonnegative, the last sum is at least P(c−x)_+² with x=2uZ_A/A. If S≤A²x, take c=S/A². Otherwise take c=(S−P x)/(A²−P), which is above x. Completing the square on this second branch gives exactly the displayed positive-part gain.

In the stationary fourth-moment application S/A=2(L_A+W_B/A). The two square terms in the lower bound are therefore

    4(L_A+W_B/A)² +4(m−1)(L_A+W_B/A−uZ_A)_+²,

where m=1/[1−P/A²]. Any certified lower bound on m can be used. This extends the all-size covariance cancellation in POOLED_COVARIANCE.md to the case where counted supports or marked signatures give a strict collision gain. The graph inequality itself uses no stationarity assumptions and makes no numerical mass exclusion.

Run `node verify_clipped_diagonal_projection.mjs`. The 114,800 exact integer slope tests cover 16,400 weighted orientation and threshold combinations. A strictly positive diagonal term with nonzero covariance occurs in 24,699 tests with u>0.
