# Incoming completion capacity and the third residual moment

Let \(A,B\) be the full row and column masses, with positive vertex weights \(p_v\), outgoing masses \(U_v\), and residuals \(r_v=(1-U_v)_+\). Write \(I_v=\sum_{u\to v}p_u r_u\), \(Z_i=\sum_{v\in i}p_vr_v\), \(D_i=\sum_{v\in i}p_vr_v^2\), \(C=\sum_vp_vr_v^3\). For a square-hitting missing family, let \(M_v\) be the weighted missing-pair marginal. Each necessary cover face can be a directed length-two path. The statements also allow redundant such paths. Any other redundant nonpath faces may either be removed before choosing the minimal cover, or retained in upper marginal charges when their coefficients are nonnegative.

In the normalized, positive-support stationary reduction, \(8M_v=6I_v-3r_v^2\), \(8M=2Z-3D\), and both part masses exceed one. Here \(Z=Z_A+Z_B,\ D=D_A+D_B\). Then
\[
8\sum_v p_v r_v M_v=6Z_A Z_B-3C .
\tag{1}
\]
Indeed each cross-part vertex pair supplies \(p_a p_b r_a r_b\) to exactly one oriented incidence in \(\sum_v p_vr_vI_v\). Multiplying the stationary marginals by \(p_vr_v\) and adding proves (1). Nonnegativity and weighted Cauchy now give
\[
 C\le2Z_AZ_B,\qquad D^2\le2Z\,Z_AZ_B,\qquad (D/Z)^2\le Z/2 .
\tag{2}
\]
The last inequality uses \(Z>0\) and \(4Z_AZ_B\le Z^2\).

Put \(m_{AAB}=8M_{AAB}\) for faces with two row vertices, and similarly \(m_{ABB}\). The ordinary side marginal gives
\[
2m_{AAB}+m_{ABB}=6(Z_B-D_B)-3D_A .
\]
In fact \(\sum_{v\in A}p_v I_v=\sum_{u\in B}p_u r_u U_u=Z_B-D_B\). Using \(m_{AAB}+m_{ABB}=2Z-3D\) yields
\[
m_{AAB}=4Z_B-2Z_A-3D_B,\qquad m_{ABB}=4Z_A-2Z_B-3D_A.
\tag{3}
\]

For a missing path \(s\to m\to t\) with endpoints in \(A\), every completing fourth vertex points into \(s\). The total weight of its completions is therefore at most \(B-U_s\le B-1+r_s\). Interchanging parts gives the other path type. Sum over missing paths. Each square has been counted at least once. The charge from source residuals is at most \(\sum_v p_vr_vM_v\), because all residuals, weights and face incidences are nonnegative. Thus the weighted square count \(Q\) satisfies
\[
\boxed{8Q\le(B-1)m_{AAB}+(A-1)m_{ABB}+6Z_A Z_B-3C.}
\tag{4}
\]
This must hold for all support sizes. It can be intersected or interpolated with the outgoing-path bound in FOURTH_MOMENT.md. The latter affords a different upper bound when a large outgoing excess is expensive.

The attached BigInt diagnostic enumerates every \(2\times2,\ 2\times3,\ 3\times3\) orientation at five integer scales and weight vectors. It verifies individual incoming capacities and the unconditional sum splitting, assigning each directed square one of its four path faces. For the residual-marginal identity it uses the signed quantity \(6I_v-3r_v^2\) on arbitrary inputs. Such inputs need not be stationary. Run `node verify_incoming_path_moment.mjs`.

IncomingPathMoment.lean supplies the finite cross-part incidence splitting, residual-marginal identity, a four-cycle incidence charge summation, side-mass elimination, and the scalar Cauchy consequence. Its checker status is recorded independently of this integer diagnostic.
