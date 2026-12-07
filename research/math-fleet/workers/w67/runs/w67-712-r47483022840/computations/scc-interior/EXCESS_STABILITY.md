# Quantitative excess in every part of mass at most four

In the normalized coefficient-eight stationary reduction write \(T_A=\sum_{v\in A}p_v(U_v-1)_+\), and use the notation of INCOMING_PATH_MOMENT.md. Both parts may have strictly excessive vertices. If \(A\le4\), then
\[
 [2A(B-1)+3]T_A\ \ge\ (19/972) Z.
\]
Interchanging parts gives the other bound. If both part masses are at most four, the excess in each is at least \(19Z/26244\), and the total weight of its strictly excessive vertices is at least \(19Z/78732\). This includes every six-strictly-active case.

Put \(e_v=(U_v-1)_+\), \(J_A=\sum_{v\in A}p_v e_v I_v\). Since \(e_v r_v=0\), stationarity gives
\[
8\sum_{v\in A}p_v e_v M_v=6J_A\le 6 Z_B T_A .
\]
A missing path with sink in \(A\) has completion mass at most \(U_t\le1+e_t\). Thus the outgoing cover bound of ONE_SIDE_EXCESS_THREE.md incurs at most \(6J_A\) in extra sink charges. The hybrid cover bound of ONE_SIDE_EXCESS_FOUR.md uses the same A-sink rule and preserves its incoming rule for paths with endpoints in B, so it also incurs at most \(6J_A\) in extra charges. The interpolation weights sum to one.

Write \(z=Z_A,\ k=z/Z,\ x=D_A/Z,\ y=D_B/Z\) and \(L_0=1-Z+[(A-1)Z_A+Z_B-D_B]/A\). The exact fourth-moment row inequality gives
\[
4(L_0+T_A/A+W_B/A)^2+2(T_A-z)^2
 \le 8Q+2A(D_A+(B-1)T_A-W_A).
\]
Its first square contributes at least \(4L_0^2+8L_0W_B/A\), and the second term is at least \(2z^2-4zT_A\). Dropping \(-2AW_A\), substituting the relevant cover bound, and absorbing \(J_B,W_B\) as in the one-sided proofs yields
\[
 0\le ZG+[2A(B-1)+6Z_B+4Z_A]T_A .
\]
For \(1<A\le3\), \(G\) is the normalized right side minus left side in equation (1) of ONE_SIDE_EXCESS_THREE.md. For \(3\le A\le4\), \(G\) is equation (2) in ONE_SIDE_SMALL_PART_FOUR.md. The constraints on \(k,x,y\) used by the scalar proofs arise from nonnegative side missing masses and hold with excess in both parts.

The earlier degree-\((5,4,2,3)\) certificate proves \(81\cdot4A^2kV[-G(1/2)]\ge228\) on \(1<A\le3\), where \(0<V=2A L_0(1/2)\le2A\le6\). Since \(k\le2/3\), this positive multiplier is at most \(11664\). The established monotonicity in \(Z\) gives \(-G(Z)\ge228/11664=19/972\). On \(3\le A\le4\) the other scalar proof gives \(-G(Z)\ge761171/24521400>19/972\). Finally \(6Z_B+4Z_A\le6Z<3\), proving the stated bound. For both masses at most four, \(2A(B-1)+3\le27\) and \(e_v\le B-1\le3\) on \(A\). This proves the last two assertions.

ExcessStability.lean states the finite marginal cost, its incoming bound, the square estimate with independent shift variables, and the numerical transfers from these gap premises.
