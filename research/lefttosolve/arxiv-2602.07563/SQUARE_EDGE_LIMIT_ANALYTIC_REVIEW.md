# Independent analytical review of the square-edge limit

Write \(t=k(k-2)(u-1)\). For \(k\ge3\) the second denominator pole has \(t=1\) exactly. The limiting zero constant is the limit of \(k(k-2)(r_k-1)\), equivalently of \(k^2(r_k-1)\). Neither is an unscaled radius. I checked the convergence from the finite recurrence and the endpoint residue. The separate exact coefficient certificate supplies the numerical root enclosure and derivative tail.

## A single pole to regularize

Set \(s=k-i\), \(1\le d\le k-s\), and \(c=(k-s-d+1)/k\). Direct substitution in the queue equation gives
\[
  A_{s,d}P_{s,d}=-t(P_{s+1,d}+cP_{s,d-1}),\qquad
  A_{s,d}=\frac{ds(k-2)}{k-s}-\left(1-\frac d{k-s}\right)t.
\]
Absent predecessors are zero, and \(P_{s,0}=1\) on every available row. For \(|t|\le R=6/5\), triangle inequality gives
\[
 |A_{s,d}|\ge ds-R+\frac{d}{k-s}(s(s-2)+R)\ge ds-R.
\]
Thus all the denominators with \(ds\ge2\) stay nonzero there. The sole exception \((s,d)=(1,1)\) has \(A=(k-2)(1-t)/(k-1)\). Its pole can propagate only through the final row. Multiplication of that row by \(1-t\) removes it exactly.

For \(s\ge2\), the bound \(|P_{s,d}|\le (6/(s-1))^d/d!\) follows by induction. After dividing by this envelope, the two predecessor ratios are at most \(((s-1)/s)^d+d(s-1)/6\). This is at most \(5ds/6-1\): equality at \((2,1)\), and for \(ds\ge3\) one uses \(d(4s+1)\ge12\). On the final row \(h_d=(1-t)P_{1,d}\). Exact cancellation gives \(|h_1|\le(6/5)\,2\,(6+1)=84/5\). Also \(|h_0|\le11/5\). An envelope \(|h_d|\le8\,6^d/d!\) works at both indices. For \(d\ge2\), the normalized contributions are bounded by \(11/40+d/6\le5d/6-1\). Therefore \(G_k=\sum_dh_d\) is analytic on the full closed disk in the sense of extending to an open neighborhood of it, with \(\sup|G_k|\le8e^6<5832\) independent of \(k\).

## Limit and identification of the real root

Let \(p^{(k)}_{s,d,r}=[t^r]P_{s,d}\) at the origin. Each multiplication by \(t\) consumes one Taylor order. Hence \(p^{(k)}_{s,d,r}=0\) for \(d>r\), and at any fixed \(s,d,r\) only finitely many predecessors, of depth at most \(r\), enter. For all sufficiently large \(k\) this complete finite set belongs to the triangular array. Each nonboundary coefficient converges by induction to
\[
 p_{s,d,r}=\frac{p_{s,d,r-1}-p_{s+1,d,r-1}-p_{s,d-1,r-1}}{sd},
 \qquad p_{s,0,r}=\mathbf1_{r=0}.
\]
All other order-zero coefficients vanish. Let \(U_r=\sum_{d=0}^r p_{1,d,r}\). The limiting Taylor coefficients of \(G_k\) are \(U_r-U_{r-1}\), with \(U_{-1}=0\). The finite sum at every order is essential even though the physical terminal row grows with \(k\).

Cauchy bounds each prelimit coefficient by \(5832R^{-r}\), hence also bounds the limit. For every \(\rho<R\), dominated convergence of the series with respective majorants \(5832(\rho/R)^r\) and \(5832r\rho^{r-1}R^{-r}\) gives uniform function and derivative convergence on \(|t|\le\rho\). This includes both endpoints \(0,1\). The finite pole-residue calculation gives
\[
 G_k(0)=1,\qquad G_k(1)=-\frac{k-1}{k-2}\left(\frac{k-2}{k}\right)^{k-2}.
\]
In particular \(G(0)=1\) and \(G(1)=-e^{-2}<0\). The sign at \(t=1\) uses a canceled pole, not a value of the unregularized transform.

The independently certified negative derivative on \([0,1]\) implies a simple positive limit zero. Uniform convergence, strict endpoint signs, and uniform derivative convergence put exactly one prelimit real zero in \((0,1)\) for all sufficiently large \(k\) and force that zero to converge to the limiting one. The positive MGF before \(u=1\), and the exact nonvanishing cleared numerator at \(u=1\), identify it as the first positive numerator zero.

The complex strengthening uses \(\Re[-2+2t-(7/16)t^2]\le-7/16\) on the unit disk. On its boundary this is an increasing quadratic function of \(\Re t\), and the harmonic maximum principle covers the interior. The independently certified strictly sub-\(1/16\) derivative tail then gives a strict negative real part throughout the closed disk. Uniform convergence transfers this property to all large \(k\). Integration of the derivative on the straight segment between any two points proves injectivity, including the boundary. The unique prelimit real zero is then also the unique complex zero of the cleared numerator in this shrinking disk about its first pole. The regularized values at \(t=0,1\) and the locations of all remaining denominator factors exclude spurious numerator zeros at the two canceled endpoints.
