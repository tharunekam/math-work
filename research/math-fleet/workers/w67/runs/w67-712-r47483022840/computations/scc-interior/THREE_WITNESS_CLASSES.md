# Simultaneous active-budget charges from three inactive witness classes

Use the receiving-both hypotheses and notation of MIXED_WITNESS_SLACK.md and WEIGHTED_MIXED_CHARGES.md. Assume stationarity and \(Z<1/2\). Retain \(qw\ge\Omega>0\), where \(w\) is the mass of the inactive first-part witness class \(W\). Define

\[
s=2-\beta-\delta-\varepsilon\ge a_{\mathrm{tot}}-1>0.
\]

## Two further classes in the opposite part

Let \(X\) consist of the inactive second-part vertices \(x\) with \(a\to x\to c\). Let \(Y\) consist of the inactive vertices \(y\) with \(c\to y\to a\). Write \(x_I,y_I\) for their masses, and let \(v\) be the inactive common outgoing mass of \(a,c\).

Active domination partitions the entire second part into the two exclusive classes and the common outgoing class. Subtracting the known active vertices gives

\[
U_a=B+E+x_I+v,\qquad
U_c=D+E+y_I+v,\qquad
b_{\mathrm{tot}}=1+q-v.
\]

Consequently

\[
x_I=\gamma-B+(b_{\mathrm{tot}}-1),\qquad
y_I=\alpha-D+(b_{\mathrm{tot}}-1).
\]

The first moment gives \(1-Z\le(a_{\mathrm{tot}}-1)(b_{\mathrm{tot}}-1)\). As \(s\ge a_{\mathrm{tot}}-1\) and \(b_{\mathrm{tot}}>1\),

\[
sx_I\ge\left[1-Z+s(\gamma-B)\right]_+=:N_X,\qquad
sy_I\ge\left[1-Z+s(\alpha-D)\right]_+=:N_Y.
\tag{1}
\]

## Disjoint face charges

For a triple of active vertices \(u_1,u_2,u_3\) and nonnegative active prices \(\lambda\), put

\[
G_\lambda(u_1,u_2,u_3)=
\mathbf1_{\{u_1,u_2,u_3\}\notin\mathcal C}
\min_{1\le i<j\le3}
(\lambda_{u_i}+\lambda_{u_j})p_{u_i}p_{u_j}.
\]

The two square charges from the first-part class \(W\) are

\[
G_W=G_\lambda(a,d,e)+G_\lambda(c,b,e).
\]

Each \(x\in X\) makes the directed square \(a\to x\to c\to d\to a\). Each \(y\in Y\) makes \(c\to y\to a\to b\to c\). Define

\[
G_X=G_\lambda(a,c,d),\qquad
G_Y=G_\lambda(a,c,b).
\]

The square-cover property charges \(Kp_xG_X\) to the external active budgets for each \(x\in X\), and similarly for \(Y\). The \(W\)-, \(X\)- and \(Y\)-face families are disjoint because each charged face has exactly one inactive vertex, which identifies its witness class. Within \(W\), its two square face families are also disjoint.

Writing \(J_i\) for the complete scaled external active budgets gives

\[
\sum_{i\in S}\lambda_iJ_i
\ge K(wG_W+x_IG_X+y_IG_Y).
\]

Multiplying by \(qs>0\), using \(qw\ge\Omega\) and applying (1), yields

\[
\boxed{
qs\sum_{i\in S}\lambda_iJ_i
\ge
K\bigl(s\Omega G_W+qN_XG_X+qN_YG_Y\bigr).
}
\tag{2}
\]

This uses the same ten active coordinates as the preceding marginal bounds. The simultaneous sum charges different witnesses to the same finite collection of external active budgets.

## Exact diagnostic

The attached standalone diagnostic checks the exact \(X,Y\) mass identities, their first-moment lower bounds, the direct simultaneous weighted charge and the final part-mass-free inequality. It tests 512 integer configurations and 68 nonnegative price choices per configuration. There are 1,536 added class-mass checks and 69,632 added simultaneous budget checks.

The samples verify the combinatorial inequalities using actual missing-face marginals. The stationary substitution defining \(J_i\) follows from the mathematical proof. The receipt records the exact source and output from the isolated JavaScript runtime and the Node replay command. Kernel formalization is pending.
