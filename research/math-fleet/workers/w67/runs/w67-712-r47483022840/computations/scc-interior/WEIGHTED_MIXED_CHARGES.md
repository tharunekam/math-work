# Weighted active-marginal charges for the two mixed squares

Use the receiving-both pattern and the complete active missing-face family from MIXED_WITNESS_SLACK.md. Retain

\[
q=1-\alpha-\gamma-E>0,\qquad
\Omega=1-Z-q(1-\beta-\delta)>0,\qquad qw\ge\Omega.
\]

For each active vertex \(i\), let

\[
J_i=Kp_i(M_i-M_i^S)\ge0
\]

be its scaled external missing marginal. These budgets use the complete active missing family.

## Arbitrary nonnegative vertex prices

Choose any nonnegative prices
\(\lambda_a,\lambda_c,\lambda_b,\lambda_d,\lambda_e\). Define

\[
g_\lambda^{(1)}
=
\mathbf1_{\{a,d,e\}\notin\mathcal C}
\min\!\left(
(\lambda_a+\lambda_d)AD,\,
(\lambda_a+\lambda_e)AE,\,
(\lambda_d+\lambda_e)DE
\right)
\]

and

\[
g_\lambda^{(2)}
=
\mathbf1_{\{c,b,e\}\notin\mathcal C}
\min\!\left(
(\lambda_c+\lambda_b)CB,\,
(\lambda_c+\lambda_e)CE,\,
(\lambda_b+\lambda_e)BE
\right).
\]

For every \(x\in W\), the square on \(a,d,e,x\) contributes at least
\(Kp_xg_\lambda^{(1)}\) to the weighted external marginals. The three candidate faces containing \(x\) have exactly the three displayed weighted costs. The square on \(c,b,e,x\) contributes at least \(Kp_xg_\lambda^{(2)}\).

The two candidate face families are disjoint. Every charged face has exactly one inactive vertex, so charges from different \(x\in W\) are also disjoint. Summing gives

\[
\sum_{i\in S}\lambda_iJ_i
\ge Kw\left(g_\lambda^{(1)}+g_\lambda^{(2)}\right).
\]

Using \(qw\ge\Omega\) proves

\[
\boxed{
q\sum_{i\in S}\lambda_iJ_i
\ge
K\Omega\left(g_\lambda^{(1)}+g_\lambda^{(2)}\right).
}
\tag{1}
\]

The prices may depend on the active weights, provided they are nonnegative.

## Explicit consequences

All prices equal to one recover the total marginal charge
\(qJ\ge2K\Omega g\).

Setting \(\lambda_e=0\) and the other four prices to one gives

\[
q(J-J_e)\ge K\Omega\,g_{\mathrm{core}},
\]

where

\[
g_{\mathrm{core}}
=
\mathbf1_{\{a,d,e\}\notin\mathcal C}\min(2AD,AE,DE)
+
\mathbf1_{\{c,b,e\}\notin\mathcal C}\min(2CB,CE,BE).
\]

In particular \(g_{\mathrm{core}}\ge g\). This uses the amount of budget available at the four core vertices.

If \(\{a,d,e\}\notin\mathcal C\), take
\(\lambda_a=D,\lambda_d=A\) and all other prices zero. Formula (1) gives

\[
\boxed{
q(DJ_a+AJ_d)\ge KAD\,\Omega\,\min(E,A+D).
}
\]

The corresponding choice \(\lambda_c=B,\lambda_b=C\) gives

\[
\boxed{
q(BJ_c+CJ_b)\ge KBC\,\Omega\,\min(E,B+C)
}
\]

when \(\{c,b,e\}\notin\mathcal C\).

## A six-variable fractional allocation system

Let \(\eta_1,\eta_2\) be the indicators that the two active faces \(ade,cbe\) are absent from \(\mathcal C\). There must exist six nonnegative variables

\[
y_{ad},y_{ae},y_{de},y_{cb},y_{ce},y_{be}
\]

satisfying

\[
y_{ad}+y_{ae}+y_{de}=\eta_1\Omega,\qquad
y_{cb}+y_{ce}+y_{be}=\eta_2\Omega
\]

and the five budget bounds

\[
\begin{aligned}
qJ_a&\ge KA(Dy_{ad}+Ey_{ae}),\\
qJ_d&\ge KD(Ay_{ad}+Ey_{de}),\\
qJ_c&\ge KC(By_{cb}+Ey_{ce}),\\
qJ_b&\ge KB(Cy_{cb}+Ey_{be}),\\
qJ_e&\ge KE(Ay_{ae}+Dy_{de}+Cy_{ce}+By_{be}).
\end{aligned}
\tag{2}
\]

To obtain the variables, for each uncovered mixed square at each \(x\in W\), choose one of its missing faces containing \(x\). Assign the weight \(p_x\) to that face type. The first three assigned masses sum to \(\eta_1w\), and the last three sum to \(\eta_2w\). Multiply all assigned masses by \(\Omega/w\). Since \(\Omega/w\le q\), the five inequalities follow from the actual external budgets. This construction proves necessity of (2) directly.

For any prices \(\lambda\ge0\), taking the indicated linear combination of (2) and minimizing the three coefficients within each group recovers (1). Thus (2) records the individual active-budget information behind all weighted price cuts.

## Exact diagnostic and scope

The standalone diagnostic tests sixty-eight nonnegative price vectors per configuration. They include all thirty-two Boolean price vectors, thirty-two deterministic integer price vectors, the active weights, a cleared reciprocal-weight vector and the two explicit per-square price choices.

Across 512 exact integer configurations, it checks 69,632 weighted marginal inequalities, including both the direct witness charge and its slack-retaining form. It also replays the degree-balance and refined-capacity ingredients on the same configurations.

The integer configurations check the combinatorial charges directly. Stationary substitution for the budgets is supplied by the mathematical derivation. The initial execution used the isolated JavaScript runtime while the native workspace was offline. Its receipt records source provenance, output and a Node replay command.

The five-active nonlinear exclusion remains open.
