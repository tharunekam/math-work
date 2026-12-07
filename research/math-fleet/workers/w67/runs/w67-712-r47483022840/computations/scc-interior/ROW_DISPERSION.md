# Weighted symmetric difference of same-side rows

In the stationary, normalized K=8 model, put D=weight(N⁺(a)△N⁺(b)) and W=|U_a−U_b|. Take X,Y for the directional exclusive masses in SOFT_PAIR_BUDGET.md. Then D=X+Y, W=|X−Y| and E_ab≤D. Without loss X≥Y, so max(X,Y)=X=(D+W)/2. Dropping the nonpositive subtraction in the continuous face bound gives 8XY≤8(g_a+g_b)+3 max(X,Y) D. Since 4XY=D²−W², this implies

    (D+W)(D−4W) ≤ 16(g_a+g_b).

Consequently D≤4W+4√(g_a+g_b). If D≤4W this is immediate. Otherwise D−4W>0 and its square is at most (D+W)(D−4W). Rows of equal weighted outgoing degree therefore have symmetric-difference mass at most 4√(g_a+g_b), for any support size. The earlier direct inequality can be sharper since the stationary Hessian allowance 3E_ab/8 for F_ab may also be intersected with the two bounds g_a/p_b and g_b/p_a.

For a probability measure q on any finite collection of A rows, write q_i=q{a:a→i} on the opposite side. On an independent pair of rows,
E[D]=2∑_i p_i q_i(1−q_i), E[W²]=2 Var_q(U), and E[g_a+g_b]=2 E_q[g]. Write T=√E[D²], V=√(2 Var_q(U)). Averaging the factored estimate and applying Cauchy gives T²≤3TV+4V²+32 E_q[g]. Thus

    2∑_i p_i q_i(1−q_i) ≤ (3V+√(25V²+128 E_q[g]))/2.

For a common outgoing degree, T²≤32 E_q[g]. The same argument applies with the sides exchanged. This comparison relates actual opposite-column dispersion to moments of any sampled row group and requires no positive lower atom mass. It is a necessary inequality, not a proof that the unrestricted stationary model is impossible.
