# Concentration with an unmarked heavy atom

Retain the disjoint marked-owner groups and S,V,D,W of HEAVY_ATOM_CONCENTRATION.md. For each heavy B atom let e_i be its mass if unmarked and zero if marked. For a in X_i and b in X_j, a sends to i and b sends to j. The unmarked ones are absent from their distinguishing marked mass. Thus

    r_a+r_b <= 2-8 min(s_i,s_j)/3-e_i-e_j.

The same weighted summation and marginal accounting now give

    (8S+3D)W + 16V + 6 sum_i e_i P_i(P-P_i) <= 12S.

For two atoms of masses above one half with exactly one unmarked, say of mass u, every cross-owner residual sum is strictly below 1/6. If P_iP_j>0, the smaller marked-owner-group total is at most 3/2-2 min(s_i,s_j)-3u/4<1/8. If their larger atom y is at least 9/16, then 8y>=9/2>3(2-u), so y can never be selected as the B middle. The entire rectangle is paid at x. For P_X>0, the weighted owner proof gives P_Y<=3 mean_X(r)/4<1/8, I_y<1/192, g_y<1/256. When y is marked, total opposite marked mass is below 9/8. When the paying group has zero mass, I_x=r_x=0; the exact marginal estimate for y is asserted only when P_X>0.
