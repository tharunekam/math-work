# Witness mass and mixed-square marginal charges in the receiving-both case

Consider a positively weighted bipartite tournament with outgoing masses \(U_v\), residuals \(r_v=(1-U_v)_+\), and a missing-triple family \(\mathcal C\) covering every alternating directed square. Suppose every vertex receives an arc from a strictly active vertex.

Let the full part masses be \(a_{\mathrm{tot}},b_{\mathrm{tot}}>1\). Assume the strictly active vertices are \(a,c\) in the first part and \(b,d,e\) in the second, with arcs

\[
a\to b\to c\to d\to a,\qquad a\to e,\qquad c\to e.
\]

Write their weights as \(A,C,B,D,E\), and their residuals as \(\alpha,\gamma,\beta,\delta,\varepsilon\). Put

\[
Z=A\alpha+C\gamma+B\beta+D\delta+E\varepsilon,\qquad
q=1-\alpha-\gamma-E.
\]

Let \(W\) consist of first-part vertices receiving from neither \(b\) nor \(d\), and let \(w\) be its total mass. The vertices \(a,c\) lie outside \(W\), and domination gives \(e\to x\) for every \(x\in W\). Thus every vertex of \(W\) is inactive and points to both \(b,d\).

## Recovering the witness mass bound

Every second-part vertex receives an arc from \(a\) or \(c\), while \(e\) receives from both. Hence

\[
b_{\mathrm{tot}}\le U_a+U_c-E
=2-\alpha-\gamma-E=1+q.
\]

In particular \(q>0\). Every first-part vertex outside \(W\) receives from \(b\) or \(d\), so

\[
a_{\mathrm{tot}}\le U_b+U_d+w=2-\beta-\delta+w.
\]

The four active-edge caps are

\[
A\le1-\delta,\quad C\le1-\beta,\quad
B+E\le1-\alpha,\quad D+E\le1-\gamma.
\]

Multiply these by \(\alpha,\gamma,\beta,\delta\), respectively, and add. This gives

\[
Z-E\varepsilon
\le
\alpha+\gamma+q(\beta+\delta).
\]

Equivalently,

\[
Z+q(1-\beta-\delta)+E(1-\varepsilon)\le1.
\tag{1}
\]

The global first-moment bound is

\[
Z=\sum_vp_v(1-U_v)_+
\ge a_{\mathrm{tot}}+b_{\mathrm{tot}}
-a_{\mathrm{tot}}b_{\mathrm{tot}}
=1-(a_{\mathrm{tot}}-1)(b_{\mathrm{tot}}-1).
\]

Both factors are positive. Apply the two part-mass bounds to obtain

\[
Z\ge1-q(1-\beta-\delta+w).
\tag{2}
\]

Combining (1) and (2) proves

\[
\boxed{E(1-\varepsilon)\le qw.}
\tag{3}
\]

This derivation uses active domination, the five-vertex active pattern and the full part masses exceeding one.

## Positivity of the witness mass at a stationary counterexample

Suppose additionally that the weights are stationary for

\[
P=3\sum_vp_vr_v^2+KM,\qquad K>0,
\]

and that \(Z<1/2\). Here \(M\) is total missing mass. Let \(M_i\) denote a missing marginal. Stationarity gives

\[
KM_i=6\sum_{u\to i}p_ur_u-3r_i^2.
\]

At \(e\), its active incoming vertices are \(a,c\). Since \(M_e\ge0\),

\[
\varepsilon^2\le2(A\alpha+C\gamma)\le2Z<1.
\]

Thus \(1-\varepsilon>0\). Together with \(E>0\), \(q>0\) and (3), this proves \(w>0\).

## The two mixed-square charges

Define

\[
g=
\mathbf1_{\{a,d,e\}\notin\mathcal C}\min(AD,AE,DE)
+
\mathbf1_{\{c,b,e\}\notin\mathcal C}\min(CB,CE,BE).
\]

For each \(x\in W\), the four-sets \(\{a,d,e,x\}\) and \(\{c,b,e,x\}\) form directed squares. If the corresponding active face is absent from \(\mathcal C\), a missing face containing \(x\) must cover that square. Its contribution to \(M_x\) is at least the indicated minimum. The two square face families are disjoint. Consequently

\[
M_x\ge g.
\]

The only strictly active vertex pointing to \(x\) is \(e\). Since \(r_x=0\), stationarity at \(x\) gives \(KM_x=6E\varepsilon\). The positivity of \(w\) therefore yields

\[
\boxed{Kg\le6E\varepsilon.}
\tag{4}
\]

For numerical work with positive \(E\), its equivalent form \(Kg/E\le6\varepsilon\) avoids vanishing raw constraint scale as \(E\) tends to zero.

## Aggregate active marginal charge

Let \(M_3\) be the mass of missing faces entirely inside the active set. Set

\[
D_2=\sum_{i\in S}p_ir_i^2,\qquad
E_S=\sum_{\substack{u,v\in S\\u\to v}}p_ur_up_v.
\]

Summing the stationary active marginals gives

\[
J=K\sum_{i\in S}p_i(M_i-M_i^S)
=6E_S-3D_2-3KM_3.
\]

Every missing face charged in the two mixed squares contains one vertex \(x\in W\) and two active vertices. It contributes twice its mass to the external active marginals. Summing over \(W\) gives

\[
2Kwg\le J.
\tag{5}
\]

Multiply (3) by \(2Kg\), and combine with (5). The inactive witness mass is eliminated,

\[
\boxed{
2KE(1-\varepsilon)g
\le
(1-\alpha-\gamma-E)(6E_S-3D_2-3KM_3).
}
\tag{6}
\]

The active-face indicators in \(g\) and the active mass \(M_3\) use the complete active missing-face family.

## Homogeneous form and exact diagnostic

For a threshold \(T>0\), use residuals \((T-U_v)_+\), assume both full part masses exceed \(T\), and put \(q=T-\alpha-\gamma-E\). The same proof gives

\[
E(T-\varepsilon)\le qw.
\]

The two bounds combined in this case are

\[
Z+q(T-\beta-\delta)+E(T-\varepsilon)\le T^2
\]

and

\[
Z\ge T^2-q(T-\beta-\delta+w).
\]

The standalone diagnostic verifies these mass inequalities and the mixed-square cover charges on 512 exact integer configurations at threshold ten. A separate exhaustive scalar loop verifies the strict residual implication from \(\varepsilon^2\le2I\le2Z<T^2\).

The sampled configurations supply exact checks of the combinatorial and algebraic steps. The mathematical proof above supplies the stationary substitution. The initial execution used the isolated JavaScript runtime while the native workspace was offline, and the receipt includes a Node replay command.

This reconstruction supplies the witness-mass premise used by the earlier conditional mixed-square scalar lemmas. The five-active nonlinear exclusion remains open.
