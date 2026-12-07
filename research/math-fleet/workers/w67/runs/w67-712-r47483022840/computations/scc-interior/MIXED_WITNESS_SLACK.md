# Retaining active-edge slack in the mixed-square bounds

Use the receiving-both notation and hypotheses of MIXED_SQUARES_RECONSTRUCTED.md. In particular both full part masses exceed one, the strictly active vertices form

\[
a\to b\to c\to d\to a,\qquad a\to e,\qquad c\to e,
\]

and every vertex receives from an active vertex. The weights are \(A,C,B,D,E\), residuals are \(\alpha,\gamma,\beta,\delta,\varepsilon\), and

\[
Z=A\alpha+C\gamma+B\beta+D\delta+E\varepsilon,\qquad
q=1-\alpha-\gamma-E>0.
\]

Let \(W\) be the first-part vertices receiving from neither \(b\) nor \(d\), with total mass \(w\).

## An exact degree-balance identity

Define the nonnegative active-edge slack

\[
\Delta=
\alpha(1-\delta-A)+\gamma(1-\beta-C)
+\beta(1-\alpha-B-E)+\delta(1-\gamma-D).
\]

Set

\[
\Omega=1-Z-q(1-\beta-\delta).
\]

Expanding the four active-edge terms gives the exact identity

\[
\boxed{\Omega=E(1-\varepsilon)+\Delta.}
\tag{1}
\]

Let \(c\) be the full common outgoing mass of \(b,d\). Let \(v\) be the inactive common outgoing mass of \(a,c\). Let

\[
S=\sum_{U_x\ge1}p_x(U_x-1)\ge0.
\]

Inclusion-exclusion and active domination give

\[
a_{\mathrm{tot}}=2-\beta-\delta-c+w,\qquad
b_{\mathrm{tot}}=1+q-v.
\]

The exact global first moment is

\[
Z=a_{\mathrm{tot}}+b_{\mathrm{tot}}
-a_{\mathrm{tot}}b_{\mathrm{tot}}+S.
\]

Substituting the two part-mass identities and rearranging yields

\[
\boxed{
qw=\Omega+qc+v(a_{\mathrm{tot}}-1)+S.
}
\tag{2}
\]

All terms following \(\Omega\) are nonnegative. Hence

\[
qw\ge\Omega=E(1-\varepsilon)+\Delta.
\tag{3}
\]

At a stationary counterexample with \(Z<1/2\), the reconstructed argument gives \(\varepsilon<1\). Thus \(\Omega>0\).

## Stronger mixed-square marginal charge

Retain the nonnegative per-witness cover charge

\[
g=
\mathbf1_{\{a,d,e\}\notin\mathcal C}\min(AD,AE,DE)
+
\mathbf1_{\{c,b,e\}\notin\mathcal C}\min(CB,CE,BE).
\]

Let \(J\) be the scaled total external active marginal. The reconstructed mixed-square counting gives \(2Kwg\le J\). Combining with (3) proves

\[
\boxed{
2K g\,[1-Z-q(1-\beta-\delta)]\le qJ.
}
\tag{4}
\]

The expression retains the full active-edge slack \(\Delta\).

## Stronger single-active capacity

Let \(J_i\) be the complete external active budgets from SINGLE_ACTIVE_CAPACITY.md. Thus \(J=\sum_iJ_i\). Let \(M_{1,e}\) be the missing mass whose only active vertex is \(e\), so

\[
KM_{1,e}\ge\max(0,2J_e-J).
\]

Put

\[
U=1-\varepsilon,\qquad
X=2-\beta-\delta-A-C,\qquad
b_I^{\max}=2-\alpha-\gamma-B-D-2E.
\]

All three quantities are nonnegative. Let \(t\) be the inactive incoming mass at \(e\), and let \(C_{eb},C_{ed}\) be the full common outgoing masses. Active domination gives

\[
0\le t\le X,\qquad C_{eb}+C_{ed}\le X-t.
\]

From the global first moment and \(b_{\mathrm{tot}}\le1+q\),

\[
a_{\mathrm{tot}}\ge1+\frac{1-Z}{q}
=2-\beta-\delta+\frac{\Omega}{q}.
\]

Since \(a_{\mathrm{tot}}=A+C+U+t\),

\[
t\ge X-U+\frac{\Omega}{q}.
\tag{5}
\]

Consequently \(qU-\Omega\ge0\), and

\[
X-t\le\min\left(X,U-\frac{\Omega}{q}\right).
\]

Set

\[
m=6\max(B\beta,D\delta),\qquad k=KEb_I^{\max}.
\]

The outneighbour and terminal-path charge from the single-active proof gives

\[
KM_{1,e}
\le6E\varepsilon U+m(X-t)+kt.
\]

Use (5), \(t\le X\), and maximize this affine expression in \(t\). Multiplying by \(q>0\) gives the division-free necessary inequality

\[
\boxed{
q\max(0,2J_e-J)
\le
6qE\varepsilon U+qkX
+(m-k)_+\min(qX,qU-\Omega).
}
\tag{6}
\]

This bound uses the same ten active coordinates and complete active missing-face family as the earlier capacity inequality.

## Exact diagnostic and scope

The accompanying diagnostic reconstructs all quantities from 512 exact integer configurations at threshold ten. It verifies the exact degree-balance identity, the retained slack, the stronger mixed charge and the refined affine capacity estimate. The sampled configurations also check the unscaled missing-marginal counting. The stationary substitutions follow from the mathematical argument.

For threshold \(T\), replace the leading one in \(\Omega\) by \(T^2\), the inner one by \(T\), and set \(q=T-\alpha-\gamma-E\), \(U=T-\varepsilon\). The diagnostic uses these homogeneous formulas.

The initial execution used the isolated JavaScript runtime while the native workspace was offline. Its receipt records the exact source and output and supplies a Node replay command. The five-active nonlinear exclusion remains open.
