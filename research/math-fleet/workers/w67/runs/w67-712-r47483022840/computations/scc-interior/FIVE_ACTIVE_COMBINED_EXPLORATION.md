# Combined receiving-both five-active numerical relaxation

This packet records a conjectural numerical exploration of the receiving-both active pattern. Its certified exclusion count is zero.

The active vertices are \(a,c\) in the first part and \(b,d,e\) in the second, with arcs

\[
a\to b\to c\to d\to a,\qquad a\to e,\qquad c\to e.
\]

The ten coordinates are the weights \((A,C,B,D,E)\) and residuals \((\alpha,\gamma,\beta,\delta,\varepsilon)\). The coefficient is \(K=8\).

## Mathematical premises

The relaxation assumes the support-minimal, jointly minimizing counterexample selected in the edge-reversal note. It uses positive weights and residuals below one, full part masses above one, active domination, and

\[
Z=\sum_{i\in S}p_ir_i<\frac12.
\]

The missing cover is inclusion-minimal. Hence each missing face is a directed path. The complete active missing family is a subset of

\[
acb,\ acd,\ abd,\ cbd,\ ade,\ cbe
\]

containing at least one of the first four faces. This gives sixty families.

The source uses the half-weight Gram conditions proved in SYMMETRIC_WALL_HESSIAN.md, the reversal conditions in EDGE_REVERSAL.md, the single-active capacity bound in SINGLE_ACTIVE_CAPACITY.md, and the reconstructed mixed-square charges in MIXED_SQUARES_RECONSTRUCTED.md.

## Eliminating full part masses

Active domination gives

\[
a_{\mathrm{tot}}\le a_{\max}=3-\beta-\delta-\varepsilon,\qquad
b_{\mathrm{tot}}\le b_{\max}=2-\alpha-\gamma-E.
\]

The source substitutes these upper bounds wherever the retained constraint becomes weaker when the relevant full part mass increases.

This applies directly to the first moment, available inactive outgoing mass, one-vertex deletion bounds, opposite-part Gram diagonal products and the second reversal repair. For a same-part principal minor, write its scaled diagonals as \(d_i,d_j\) and its lower off-diagonal entry as \(c\). In the region where the common-incoming lower bound grows with the opposite-part mass, the derivative of \(d_id_j-c^2\) is \(d_i+d_j-2c\), which is nonnegative under the retained pair-direction condition. In the constant region, the derivative is nonnegative because both diagonal entries are nonnegative. The pair-direction bound itself is nondecreasing through this substitution.

The inactive-deletion upper bound also increases through this substitution. Both active part masses are below two. The first moment and \(Z<1/2\) imply total mass above \(2+\sqrt2\), so the active opposite-part mass exceeds \((1-L_I)_+\), where \(L_I\) is inactive mass.

## External active marginals

Let

\[
D_2=\sum_{i\in S}p_ir_i^2,\qquad
E_S=\sum_{\substack{u,v\in S\\u\to v}}p_ur_up_v.
\]

For each complete active family, let \(M_3\) be its weighted mass. The exact external active budgets are

\[
J_i=6p_i\sum_{u\to i}p_ur_u-3p_ir_i^2
-K\sum_{\substack{T\subseteq S,\ T\in\mathcal C\\i\in T}}\prod_{v\in T}p_v.
\]

Set \(J=\sum_iJ_i\) and \(s=\max(0,2\max_iJ_i-J)\). If \(m_j\) denotes missing mass with exactly \(j\) active vertices, the retained bounds are

\[
Km_1\ge s,\qquad
K(m_1+m_2)\ge\frac{J+s}{2},
\]

and

\[
Km_0\le
2Z-3D_2-KM_3-\frac{J+s}{2}.
\]

The source requires the last upper bound to be nonnegative.

## Further scalar conditions

The one-sided variation increasing all active weights gives

\[
\sum_{i\in S}p_i(U_i^S)^2-D_2
\ge\frac K3(m_1+m_2).
\]

Scaling the two whole parts in nonnegative directions gives

\[
3h_A-2Z\ge0,\qquad3h_B-2Z\ge0,\qquad
(3h_A-2Z)(3h_B-2Z)\ge Z^2,
\]

where \(h_A=A+C\) and \(h_B=B+D+E\).

Deleting one active vertex gives

\[
1-2Z\le3p_i^2(b_i-1+r_i).
\]

Deleting all active vertices gives the necessary upper-bound comparison

\[
1-(1-L_I)_+^3
\le3(a_Ih_B^2+b_Ih_A^2)+Km_0.
\]

The source also includes the complete active-face marginal bounds, active outgoing-mass constraints, half-Gram principal minors, edge-reversal conditions and both mixed-square charges. The per-witness mixed charge is divided by \(E>0\), giving \(Kg/E\le6\varepsilon\).

## Search and replay

The source performs deterministic projected inverse-BFGS searches with finite-difference gradients. It uses five starting points per symmetry representative and at most five hundred iterations per start. The penalty is the sum of squared negative constraint values.

The numerical box is

\[
0.002\le p_i,r_i\le0.998,
\]

and the objective constraint is \(Z\le0.4999\).

The simultaneous swap \(a\leftrightarrow c,\ b\leftrightarrow d\) preserves the orientation and exchanges the six face bits in pairs. There are thirty-three representatives. The source transports their saved points to all sixty complete families and re-evaluates every transported constraint and penalty.

The replay observed a smallest penalty of approximately \(0.003967210819196153\). Every returned point violates at least one retained constraint. These local floating-point searches leave global infeasibility and the positive-domain boundary limits unresolved.

The exact stored standalone source was replayed in the isolated JavaScript runtime. Its thirty-three representative records matched the initial run byte-for-byte. The resulting sixty-family output and source hashes are recorded in the accompanying runtime receipt. The Node replay command is

\[
\texttt{node five\_active\_combined\_exploration.mjs}.
\]

The five-active nonlinear exclusion remains open.
