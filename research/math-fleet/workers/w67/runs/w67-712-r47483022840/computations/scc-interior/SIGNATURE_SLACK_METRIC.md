# Euclidean distances and signed circuit budgets from the same-side Hessian

Fix the orientation and selected cover along the positive generic minimizing sequence at threshold one and coefficient eight. On one side let c_i be the column indicating the opposite marks pointing to i. Write g_ij=Σ_a w_a c_ia c_ja using their limiting weights and g_i=g_ii. Let F_ij be the total weight of selected middles between i,j, with F_ii=0. The same-side principal Hessian at each smooth perturbed point, divided by its positive scalar prefactor, is H=G+(4/3)F. Own-side outgoing masses are fixed under such variations. Only marked opposite rows contribute residual curvature. The cubic missing cost contributes K/6 times the symmetric off-diagonal F entries, and the linear perturbation has no Hessian. Continuity gives H positive semidefinite at the limiting minimizer using precisely the marked incoming rows.

## Pair distances

Take Gram vectors v_i for H. Then S_ij=3(g_i+g_j−2g_ij)−8F_ij=3||v_i−v_j||². Every triple satisfies (S_ij+S_jk−S_ik)²≤4S_ij S_jk by vector Cauchy. Vector norms give 8F_ij≤6(√(g_i g_j)−g_ij), improving the directional cap by 3(√g_i−√g_j)². If S_ij=0 then g_i=g_j and H_ik=H_jk for every k. These implications also apply to unmarked vertices of the chosen side.

In a local face cover, if U_ij bounds F_ij above and L_ij is the weight of selected known middles, S_ij lies in [max(0,3E_ij−8U_ij),3E_ij−8L_ij], E_ij=g_i+g_j−2g_ij. If the lower bound for S_ik exceeds the sum of the upper bounds for S_ij,S_jk, the squared excess cannot exceed four times their product. This test uses cleared integer arithmetic.

## Signed circuit charges

For any relation Σ_i z_i c_i=0, positivity of zᵀHz gives

    Σ_{i<j:z_i z_j<0}|z_i z_j| F_ij ≤ Σ_{i<j:z_i z_j>0}z_i z_j F_ij.

Strict curvature at each perturbed minimum implies existence of a selected positive-pair face on the fixed graph as in SIGNED_SIGNATURE_CURVATURE.md. The numerical limiting inequality is non-strict. Upper-bound each positive term and charge known negative-pair faces against this combined budget. Positive upper bounds can use the principal-minor formula above and F_ij≤min(M_i/p_j,M_j/p_i). The upper bound is zero whenever 4p_i p_j+3min(p_i r_i,p_j r_j)>3Z_side, by THREE_MARK_TOTAL.md.

Pure directional caps satisfy Σ_{i<j}z_i z_j E_ij=0 because both Σ_i z_i c_i and Σ_i z_i g_i vanish. Their sum alone consequently gives no additional negative-pair constraint. The principal-minor, marginal and forbidden-pair bounds can shrink the positive side. A general z without a kernel relation may add 3Σ_a w_a(Σ_i z_i c_ia)² to the right of the eight-scaled comparison.

Run `node verify_signature_slack.mjs`. The diagnostic builds valid Gram examples using convex combinations of G and the kernel min(g_i,g_j), which is Gram by the overlap lengths of [0,g_i] and [0,g_j]. It checks triangle determinants, signed circuit charges and directional cancellation. The local-minimum implication is proved analytically.
