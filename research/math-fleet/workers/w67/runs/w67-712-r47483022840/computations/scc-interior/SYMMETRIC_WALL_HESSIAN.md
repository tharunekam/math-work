# Symmetric residual-wall Hessian and half-weight Gram bounds

Let a finite oriented graph carry positive weights \(p_i\), outgoing masses \(U_i\), and residuals \(r_i=(1-U_i)_+\). Let \(\mathcal C\) be a fixed family of triples, with total mass \(M\), and let \(K\ge0\). Assume that \(p\) is an interior local minimum of

\[
P(p)=3\sum_i p_i r_i^2+KM.
\]

For distinct vertices \(i,j\), write \(M_{ij}\) for the sum of the weights of third vertices completing a triple of \(\mathcal C\) with \(i,j\). Set \(M_{ii}=0\). Let \(a_u\) be the indicator vector of the outneighbours of \(u\).

## Symmetric second differences at the walls

For a direction \(z\), put \(d_u=\sum_{u\to v}z_v\). At a strictly active vertex \(U_u<1\), the limit of its contribution to

\[
\frac{P(p+sz)+P(p-sz)-2P(p)}{6s^2}
\]

is

\[
p_ud_u^2-2z_ur_ud_u.
\]

At a wall vertex \(U_u=1\), the positive parts from the two perturbations give

\[
(-sd_u)_+^2+(sd_u)_+^2=s^2d_u^2.
\]

Its contribution to the limit is therefore \(\tfrac12p_ud_u^2\). At \(U_u>1\), its contribution vanishes for sufficiently small \(s\). The missing-triple polynomial contributes its ordinary quadratic term.

Consequently the symmetric matrix

\[
Q^{\mathrm{sym}}_{ij}
=
\sum_{\substack{u\to i,\ u\to j\\U_u<1}}p_u
+\frac12\sum_{\substack{u\to i,\ u\to j\\U_u=1}}p_u
-r_i\mathbf1_{i\to j}-r_j\mathbf1_{j\to i}
+\frac K6 M_{ij}
\]

satisfies

\[
z^{\mathsf T}Q^{\mathrm{sym}}z
=
\lim_{s\to0}
\frac{P(p+sz)+P(p-sz)-2P(p)}{6s^2}
\ge0.
\]

Thus \(Q^{\mathrm{sym}}\) is positive semidefinite. Positivity of all weights makes both sufficiently small perturbations admissible.

## A computable Gram augmentation

Add the positive semidefinite matrix

\[
\frac12\sum_{U_u>1}p_u a_u a_u^{\mathsf T}.
\]

The resulting matrix is

\[
Q^{1/2}_{ij}
=
\frac12\sum_{u\to i,\ u\to j}p_u
+\frac12\sum_{\substack{u\to i,\ u\to j\\U_u<1}}p_u
-r_i\mathbf1_{i\to j}-r_j\mathbf1_{j\to i}
+\frac K6 M_{ij}.
\]

It is positive semidefinite. Its diagonal is half the sum of the full and strictly active incoming masses.

The result holds at arbitrary finite support size. The local-minimum premise supplies the required second-order inequality.

## Same-part pairs in a bipartite tournament

Suppose \(i,j\) lie in the same part. Let \(D_{ij}\) be the full mass of opposite-part vertices distinguishing \(i,j\), and let \(D_{ij}^S\) be its strictly active contribution. The direction \(e_i-e_j\) gives

\[
\boxed{KM_{ij}\le\frac32(D_{ij}+D_{ij}^S).}
\]

For explicit principal-minor bounds, suppose also that \(i,j\) are strictly active. Let \(b\) be the full opposite-part mass. Define

\[
A_i=\sum_{\substack{u\to i\\U_u<1}}p_u,\qquad
A_j=\sum_{\substack{u\to j\\U_u<1}}p_u.
\]

Write \(c_{\mathrm{in}},c_{\mathrm{out}}\) for the common incoming and outgoing masses restricted to strictly active vertices. Set

\[
c_0=\max(0,c_{\mathrm{in}},b-2+r_i+r_j+c_{\mathrm{out}}).
\]

Incoming/outgoing inclusion-exclusion gives \(c_0\le C_{\mathrm{in}}\), the full common incoming mass. For every \(0\le m_{ij}\le M_{ij}\), the principal minor of \(2Q^{1/2}\) therefore yields

\[
\boxed{
\left(c_0+c_{\mathrm{in}}+\frac K3m_{ij}\right)^2
\le
(b-1+r_i+A_i)(b-1+r_j+A_j).
}
\]

The distinguishing mass can be bounded using active common-neighbour data,

\[
D_{ij}\le
\min\left(
2-r_i-r_j-2c_{\mathrm{out}},
2b-2+r_i+r_j-2c_{\mathrm{in}}
\right).
\]

These formulas require only the full opposite-part mass and the active orientation data.

## Opposite-part pairs

Suppose \(i,j\) are strictly active and \(i\to j\). Let \(b_i,b_j\) be their respective full opposite-part masses, and retain the active incoming masses \(A_i,A_j\). Common incoming neighbours are absent in a bipartite tournament, so the principal minor gives

\[
\left(-2r_i+\frac K3M_{ij}\right)^2
\le
(b_i-1+r_i+A_i)(b_j-1+r_j+A_j).
\]

Stationarity gives

\[
\frac K3M_i=2\sum_{u\to i}p_ur_u-r_i^2.
\]

Since \(p_jM_{ij}\le M_i\) and \(p_iM_{ij}\le M_j\), a nonnegative lower bound \(m_{ij}\) supplies the interval

\[
\ell=\frac K3m_{ij}\le\frac K3M_{ij}\le u,
\]

where

\[
u=
\min\left(
\frac{2\sum_{v\to i}p_vr_v-r_i^2}{p_j},
\frac{2\sum_{v\to j}p_vr_v-r_j^2}{p_i}
\right).
\]

Its interval must be nonempty and

\[
\boxed{
\max(0,\ell-2r_i,2r_i-u)^2
\le
(b_i-1+r_i+A_i)(b_j-1+r_j+A_j).
}
\]

## Exact diagnostic and current scope

The standalone JavaScript diagnostic checks the full symmetric second-difference identity, the half-weight Gram augmentation and the same-part pair-direction formula using BigInt arithmetic. It covers 768 deterministic integer instances, including 489 instances with residual walls.

For integer threshold \(T\), weights \(p\), direction \(z\) and scale \(n=128\), the diagnostic evaluates the objective at \(np+z\), \(np-z\) and \(np\). It verifies the exact wall correction

\[
P(np+z)+P(np-z)-2n^3P(p)
=
6n\,z^{\mathsf T}Q^{\mathrm{sym}}z
-3\sum_{U_u=T}z_ud_u|d_u|,
\]

with threshold \(nT\) in the scaled evaluations. The finite scale preserves every strict residual sign in the tested instances. The mathematical limit above gives the PSD implication at a local minimum.

The initial exact run used the isolated JavaScript runtime while the native workspace was offline. Its receipt records the source, output and Node replay command. These are necessary conditions for a local minimum. The five-active nonlinear exclusion remains open.
