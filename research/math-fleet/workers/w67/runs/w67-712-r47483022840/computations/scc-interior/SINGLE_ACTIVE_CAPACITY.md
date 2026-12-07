# A single-active marginal capacity bound in the receiving-both case

Let a finite bipartite tournament have positive weights \(p\), outgoing masses \(U_v\), residuals \(r_v=(1-U_v)_+\), and a family \(\mathcal C\) of missing triples covering every alternating directed square. Fix \(K>0\). Suppose every face in \(\mathcal C\) is a directed path, every vertex receives an arc from a strictly active vertex, and the positive weights are stationary for

\[
P=3\sum_v p_vr_v^2+KM.
\]

Here \(M=\sum_{T\in\mathcal C}\prod_{v\in T}p_v\). An inclusion-minimal square cover has the required directed-path property, since each of its faces belongs to a directed square.

Assume that the strictly active set is \(S=\{a,c,b,d,e\}\), with \(a,c\) in one part and \(b,d,e\) in the other. Its arcs are

\[
a\to b\to c\to d\to a,\qquad a\to e,\qquad c\to e.
\]

Write the respective positive weights as \(A,C,B,D,E\), and the residuals as \(\alpha,\gamma,\beta,\delta,\varepsilon\). All five residuals are positive and at most one.

## Complete active marginal budgets

For a vertex \(i\), write \(M_i\) for its missing marginal and \(M_i^S\) for the part coming from missing faces contained in \(S\). Define

\[
J_i=Kp_i(M_i-M_i^S),\qquad J=\sum_{i\in S}J_i.
\]

Stationarity supplies the computable formula

\[
J_i=
6p_i\sum_{u\to i}p_ur_u-3p_ir_i^2
-K\sum_{\substack{T\in\mathcal C,\ T\subseteq S\\i\in T}}
\prod_{v\in T}p_v.
\]

Only strictly active incoming vertices contribute to the first sum.

The active-face contribution uses the full family \(\mathcal C\cap\binom S3\). The eligible directed-path faces are

\[
\{a,c,b\},\ \{a,c,d\},\ \{a,b,d\},\ \{c,b,d\},\
\{a,d,e\},\ \{c,b,e\}.
\]

At least one of the first four belongs to \(\mathcal C\). Consequently the complete active family has sixty possible choices before further constraints.

Let \(M_{1,e}\) be the mass of missing faces whose only strictly active vertex is \(e\). A missing face outside \(S\) contributes its mass once to each incident active marginal. A face with \(e\) and one other active vertex cancels from \(2J_e-J\). A face with only \(e\) contributes its mass once, and every face avoiding \(e\) has a nonpositive contribution. Hence

\[
\boxed{KM_{1,e}\ge\max(0,2J_e-J).}
\]

For the total mass \(M_1\) of faces with exactly one active vertex, the same argument gives

\[
KM_1\ge\max\left(0,2\max_{i\in S}J_i-J\right).
\]

## Charge to outneighbours and terminal paths

Every outneighbour of \(e\) is inactive. Split the faces counted by \(M_{1,e}\) according to whether they contain an outneighbour of \(e\).

The first class has mass at most

\[
\sum_{e\to v}p_vM_v.
\]

In the second class, the directed-path property forces the form \(u\to v\to e\), with \(u,v\) inactive. Let \(t\) be the total inactive incoming mass at \(e\), and let \(b_I\) be the total inactive mass in the part containing \(e\). This second class has mass at most \(Etb_I\). Therefore

\[
KM_{1,e}\le
K\sum_{e\to v}p_vM_v+KEtb_I.
\]

Stationarity at an inactive vertex \(v\) gives \(KM_v=6\sum_{u\to v}p_ur_u\). If \(C_{eb}\) and \(C_{ed}\) denote the full common outgoing masses of the indicated vertices, double counting yields

\[
K\sum_{e\to v}p_vM_v
=
6E\varepsilon(1-\varepsilon)
+6B\beta C_{eb}+6D\delta C_{ed}.
\]

## Elimination of the inactive masses

Put

\[
X=2-\beta-\delta-A-C
\]

and

\[
b_I^{\max}=2-\alpha-\gamma-B-D-2E.
\]

Both are nonnegative under the hypotheses.

Every vertex in the opposite part receives an arc from at least one of \(b,d,e\). For a vertex covered \(k\ge1\) times, its contribution to the two overlaps \(C_{eb}+C_{ed}\) is at most \(k-1\). Writing \(a_{\mathrm{tot}}\) for that part's full mass, this gives

\[
C_{eb}+C_{ed}
\le U_b+U_d+U_e-a_{\mathrm{tot}}.
\]

Since \(a,c\) both point to \(e\),

\[
a_{\mathrm{tot}}=A+C+t+U_e.
\]

Consequently

\[
C_{eb}+C_{ed}\le X-t,\qquad 0\le t\le X.
\]

Every vertex in the part containing \(e\) receives an arc from \(a\) or \(c\), and \(e\) receives from both. Thus

\[
B+D+E+b_I\le U_a+U_c-E
=2-\alpha-\gamma-E,
\]

which proves \(0\le b_I\le b_I^{\max}\).

The remaining expression is affine in \(t\). Using \(0\le t\le X\),

\[
6B\beta C_{eb}+6D\delta C_{ed}+KEtb_I
\le
X\max\left(6B\beta,6D\delta,KEb_I^{\max}\right).
\]

Combining all inequalities proves

\[
\boxed{
\max(0,2J_e-J)
\le
6E\varepsilon(1-\varepsilon)
+
(2-\beta-\delta-A-C)
\max\!\left(
6B\beta,\,
6D\delta,\,
KE(2-\alpha-\gamma-B-D-2E)
\right).
}
\]

This necessary condition uses the five active weights, their residuals and the complete active missing-face family. The full part masses have been eliminated.

## Exact diagnostic and current scope

The accompanying standalone JavaScript checks the combinatorial and algebraic ingredients on 1,024 exact integer instances with threshold ten and coefficients six and eight. It checks the single-active budget inequality, the outneighbour marginal charge, terminal-path capacity, overlap surplus, weighted residual double counting and the final affine capacity estimate.

The sampled configurations satisfy the prescribed active pattern and active domination. The diagnostic checks the identities and inequalities used around the stationary substitution. Stationarity of the sampled configurations is outside its premises. The mathematical derivation above supplies the stationary implication.

The source was replayed byte-for-byte in the isolated JavaScript runtime while the native workspace was offline. Its receipt records that execution and gives a Node replay command. The five-active nonlinear exclusion remains open.
