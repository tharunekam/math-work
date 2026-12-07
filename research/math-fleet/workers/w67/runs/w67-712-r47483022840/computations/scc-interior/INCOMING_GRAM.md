# Principal-minor bounds from the full incoming-neighbour Gram matrix

Consider a finite bipartite tournament with positive weights \(p\), a fixed family \(\mathcal C\) of missing triples, and \(K\ge0\). Write \(U_v\) for outgoing mass, \(r_v=(1-U_v)_+\), and \(M\) for total missing-triple mass. Assume \(p\) is an interior local minimum of

\[
P=3\sum_v p_vr_v^2+KM
\]

in the positive orthant. For distinct \(i,j\), let \(M_{ij}\) be the sum of the weights of third vertices completing a missing triple with \(i,j\). Set \(M_{ii}=0\).

## The full incoming-neighbour Gram matrix

The maximal second-order matrix has entries

\[
Q_{ij}=
\sum_{\substack{u\to i,\ u\to j\\U_u\le1}}p_u
-r_i\mathbf1_{i\to j}-r_j\mathbf1_{j\to i}
+\frac K6M_{ij}.
\]

It is positive semidefinite. At a residual wall, the one-sided quadratic contribution is bounded above by the full square in either direction. Interior local minimality and the zero first derivative imply nonnegativity of this upper quadratic form in every direction.

For each vertex \(u\), let \(a_u\) be the indicator vector of its outneighbours. The matrix

\[
\sum_{U_u>1}p_u a_u a_u^{\mathsf T}
\]

is positive semidefinite. Adding it to \(Q\) gives another positive semidefinite matrix,

\[
Q^+_{ij}=
\sum_{u\to i,\ u\to j}p_u
-r_i\mathbf1_{i\to j}-r_j\mathbf1_{j\to i}
+\frac K6M_{ij}.
\]

Its diagonal entries are the full incoming masses.

## Two strictly active vertices in the same part

Let \(i,j\) satisfy \(U_i,U_j<1\) and lie in the same part. Let \(b\) be the full mass of the opposite part. Let \(C_{\mathrm{in}}\) and \(C_{\mathrm{out}}\) be their common incoming and common outgoing masses. Their principal minor gives

\[
\left(C_{\mathrm{in}}+\frac K6M_{ij}\right)^2
\le(b-1+r_i)(b-1+r_j).
\]

Let \(c_{\mathrm{in}},c_{\mathrm{out}}\) be the common-neighbour masses restricted to strictly active vertices. Inclusion-exclusion gives

\[
C_{\mathrm{in}}=b-U_i-U_j+C_{\mathrm{out}}.
\]

Consequently

\[
c_0=\max(0,c_{\mathrm{in}},b-2+r_i+r_j+c_{\mathrm{out}})
\]

satisfies \(0\le c_0\le C_{\mathrm{in}}\). Every nonnegative lower bound \(m_{ij}\le M_{ij}\) therefore satisfies

\[
\boxed{\left(c_0+\frac K6m_{ij}\right)^2
\le(b-1+r_i)(b-1+r_j).}
\]

The mass contributed by selected missing active faces containing \(i,j\) is one such lower bound. This condition uses active data and the full part mass.

The full incoming pair-direction inequality is

\[
2\left(C_{\mathrm{in}}+\frac K6M_{ij}\right)
\le2b-2+r_i+r_j.
\]

At equality, \(e_i-e_j\) lies in the kernel of \(Q^+\). Its two corresponding diagonal entries agree, forcing \(r_i=r_j\). This equality statement concerns the full incoming pair-direction inequality just displayed.

## A strictly active pair in opposite parts

Suppose \(i\to j\). Their common incoming-neighbour mass is zero. Let \(b_i,b_j\) be their respective opposite-part masses. Their principal minor gives

\[
\left(-r_i+\frac K6M_{ij}\right)^2
\le(b_i-1+r_i)(b_j-1+r_j).
\]

The missing marginals satisfy

\[
p_jM_{ij}\le M_i,\qquad p_iM_{ij}\le M_j.
\]

Stationarity gives

\[
\frac K6M_i=\sum_{u\to i}p_ur_u-\frac12r_i^2.
\]

Thus an active-face lower bound \(m_{ij}\) gives the interval

\[
\ell=\frac K6m_{ij}\le\frac K6M_{ij}
\le u=
\min\left(
\frac{\sum_{v\to i}p_vr_v-r_i^2/2}{p_j},
\frac{\sum_{v\to j}p_vr_v-r_j^2/2}{p_i}
\right).
\]

The interval must be nonempty, and

\[
\max(0,\ell-r_i,r_i-u)^2
\le(b_i-1+r_i)(b_j-1+r_j).
\]

## Verification scope

These are necessary local-minimum conditions. They retain residual-wall vertices in the Gram augmentation. The five-active nonlinear exclusion remains open.

The accompanying standalone JavaScript diagnostic checks the Gram augmentation identity, incoming/outgoing inclusion-exclusion, marginal lower bounds, and principal-minor lower estimates on exact integer instances. The initial diagnostic was executed in the isolated JavaScript runtime while the native workspace was offline. Its receipt records that execution and includes a Node replay command.
