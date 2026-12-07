# A three-mark side has mass above 11/4

In the setting of POOLED_ROW_MASS.md, if the smaller part has mass at most 21/10 and at most seven vertices, and the larger has at most 127 vertices, its larger mass exceeds 11/4. In particular a side with exactly three marks in the generic limiting construction has mass greater than 11/4. Its opposite part has at most seven vertices by distinct nonempty predecessor signatures and mass at most 21/10. It is the smaller part by ROW_MASS_FIVE_HALVES.md. The three-mark side itself has at most 127 vertices by the same signature injectivity, since there are at most seven opposite marks.

In the ordered-pair fourth-moment identity let s_ij be the mass of the symmetric difference of the outgoing neighbourhoods of i,j in A. Since s_ii=0, weighted Cauchy on the distinct pairs gives

    Σ_{i,j}p_i p_j s_ij² ≥ (Σ_{i,j}p_i p_j s_ij)²/[A²−Σ_i p_i²].

If there are at most n≥2 vertices, Σ_i p_i²≥A²/n. The leading square in the A row is therefore at least 4m_A(L_A+W_B/A)² for m_A=n/(n−1). Apply the analogous m_B to the B row. The subtraction of the outgoing-degree variance stays unchanged.

The pooled costs are C_A=2wA+8(1−w)m_B L_B/B and C_B=8w m_A L_A/A+2(1−w)B. In the Cauchy denominator of POOLED_ROW_MASS.md replace w by wm_A and 1−w by (1−w)m_B. Each contribution of the leading row square carries the corresponding m, including 4L_0², the linear 8L_0/A term and the 4Z_B/A² quadratic term. All other steps and parameter domains are the same.

Run `node verify_pooled_row_mass.mjs support_diagonal_mass_trees.json`. The computation with support bounds (127,7) excludes 23/10≤A≤11/4, B≤21/10 in 348,522 rational leaves, 1,388 empty, maximum depth 34. The receipt supplies the exact strict minimum gap. This is a conditional mass bound in the stationary problem.
