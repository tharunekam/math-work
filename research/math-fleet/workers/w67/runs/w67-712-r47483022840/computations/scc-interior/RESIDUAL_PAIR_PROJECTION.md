# A residual covariance term in the ordered-pair square count

Take one part of mass A in a finite weighted bipartite tournament. Write s_ij for the total mass of opposite vertices at which the outgoing incidences of i,j differ. Let S=Σ p_i p_j s_ij, S₂=Σ p_i p_j s_ij², and C=Σ p_i p_j r_i s_ij. The sums run over all ordered pairs in A. Here U is outgoing mass, r=(1−U)_+, e=(U−1)_+, Z_A=Σ_A p_i r_i, D_A=Σ_A p_i r_i², T_A=Σ_A p_i e_i. Put I_v=Σ_{i→v}p_i r_i, J_B=Σ_B p_v e_v I_v and F_B=Σ_B p_v r_v I_v.

At any positive threshold t, with r=(t−U)_+ and e=(U−t)_+, the following identity holds.

    C = Z_A (At+T_A−Z_A) + (2t−A)(t Z_A−D_A) + 2J_B−2F_B.

Indeed for fixed i the mass of the symmetric differences over j is Σ_B p_v (A−U_v) + Σ_{i→v} p_v(2U_v−A). The first sum is the total outgoing incidence weight from A, equal to At+T_A−Z_A. Sum with weights p_i r_i, expand U_v=t+e_v−r_v and use Σ_B p_v I_v=t Z_A−D_A. The two oriented components satisfy F_A+F_B=Z_A Z_B. These are exact identities with no stationarity condition.

On the ordered-pair space put K_A=C−Z_A S/A and V_A=A D_A−Z_A². For every real u one has

    S₂ ≥ S²/A² + 4u K_A − 2u² V_A.

Subtract the weighted mean S/A² and project onto r_i+r_j−2Z_A/A. The latter has squared norm 2V_A and inner product 2K_A with s. Expanding its residual square gives the bound. For V_A>0 the optimal improvement over the ordinary Cauchy estimate is 2K_A²/V_A. The unoptimized version also holds at V_A=0. For any support size it can be inserted directly in 8Q=S₂−Σp_i p_j(U_i−U_j)² from FOURTH_MOMENT.md.

There is also a simultaneous improvement of the collision-corrected estimate in SUPPORT_DIAGONAL_MASS.md. Let n=A²−Σp_i² be the mass on i≠j, H=2(A Z_A−Σ p_i²r_i), H₂=2A D_A+2Z_A²−4Σ p_i²r_i². On the distinct pairs the corresponding regressor r_i+r_j has total H and sum of squares H₂. The response on pairs with i=j is zero, so its distinct-pair totals are S, S₂ and 2C for the first, squared and mixed moments. Orthogonal projection there gives

    (n H₂−H²)(n S₂−S²) ≥ (2n C−H S)².

This remains valid with zero Gram determinant, without division. If the determinant is positive, the additional term over S²/n is (2nC−HS)²/[n(n H₂−H²)].

At threshold one substitute S=2A L_A+2W_B from ROW_MASS_SQUARE.md. The exact increment is then determined by

    K_A = (A−2)[D_A + Z_A(T_A−Z_A)/A]
          + (2Z_A/A)[(A−1)Z_B+D_B−W_B] + 2J_B−2F_B.

This formula identifies both the cost and the benefit of using a positive u in a linear projection. It changes the W_B coefficient and puts a positive 8u J_B on the lower-bound side of the square inequality. On pooling both rows with weights w and 1−w, choosing w u_A=(1−w)u_B combines the F terms through F_A+F_B=Z_A Z_B. The identities and inequalities are unconditional. No numerical stationary mass threshold is claimed from this projection alone.

Run `node verify_residual_pair_projection.mjs`. Its 16,400 exact integer checks cover every oriented 2×2, 2×3, 3×2 and 3×3 matrix with five weight assignments and five threshold choices. The ordered covariance is nonzero in 10,207 cases and the distinct-pair covariance is nonzero in 9,741. The replay directly sums all ordered pairs and verifies both division-free Gram determinants and the conditional first-moment identity.
