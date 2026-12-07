# Diagonal refinement of the weighted trace bound

Let p_i be positive weights of n≥2 rows in a weighted bipartite orientation. Use A=Σp_i, w_i=p_i/A and the notation s_ij,S,m_i,m,L_ij of FINITE_TRACE_PROJECTION.md. Set t=S/(2A). Then

    Σ_ij p_i p_j L_ij² ≥ 4t²/(n−1)
      + Σ_i [p_i(2m_i−m)−2t(1−w_i)/(n−1)]²/(1−w_i).

The correction can be added while retaining the complete additive endpoint energy. Let C_ij=−√(p_i p_j)L_ij/2, z_i=√w_i and P=I−zzᵀ. Then Cz=0, tr C=t and E=C−tP/(n−1) has trace zero and Ez=0. Orthogonality gives 4‖C‖²_F=4t²/(n−1)+4‖E‖²_F. In row i, Σ_{j≠i}E_ij√w_j=−E_ii√w_i. Cauchy yields Σ_j E_ij²≥E_ii²/(1−w_i). Since 2C_ii=p_i(2m_i−m), the claimed bound follows.

For any real test values f_i the correction is at least [Σ_i f_i{p_i(2m_i−m)−2t(1−w_i)/(n−1)}]²/Σ_i(1−w_i)f_i², when the denominator is positive. The unrefined trace bound using n−1 is sharp exactly when C=tP/(n−1). In that case s_ij=t(1/p_i+1/p_j)/(n−1) for distinct i,j, by undoing the weighted diagonal similarity and writing s_ij=G_ii+G_jj−2G_ij. The statements include t=0.

Run `node verify_trace_diagonal.mjs` for the exact integer controls, including the equality shape.