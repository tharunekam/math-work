# A one-dimensional entropy comparison for global dense saddle dominance

The variational inequality (1) of dense_right_entropy_lift.md is over all real label laws. The following reduction bounds it using one real entropy parameter. It applies with a freely selected positive reference density on the ordered quantile interval at each scalar cutoff. Its comparison is general; it does not assert global dominance at an untested spectral point.

Fix a continuous positive density \(p\) with unit mass and let \(A(r)=\int_r^1p\). On a chosen complex contour \(b=z\beta\), use the usual reference age \(J'=b[X-(X-v)J]\), \(X=(1+A)/2\), initially one, and suppose \(J\ne0\). Let
\[
 H_p=-\Re(zT_*)+\int p\log(|bJ|/p)-\frac12\int (\Re b)A(1-A).
\]
Define \(Z(r)=\int_r^1 p(s) e^{-\int_r^s (X-v)b}/J(s)\,ds\) and
\[
 \psi(r)=\log(|bJ|/p)+\frac12\int_0^r
    [\Re\{b(1-J)Z\}-(\Re b)(1-2A)]\,ds.
\]
This is the spatial first-variation field on replacing uniform labels by \(p\,dr\).

Let \(d=D(\mu\|p\,dr)\) and \(K(q,A)=q\log(q/A)+(1-q)\log[(1-q)/(1-A)]\). By applying entropy to the two sets \([0,r),[r,1]\), the tail \(A_\mu(r)\) must lie in the interval \([A-m_-,A+m_+]\) determined by \(0\le q\le1, K(q,A)\le d\). These numbers are obtained by monotone one-sided inversion, with their continuous endpoint conventions for \(A=0,1\). Put \(m=\max(m_-,m_+)\), \(e=A_\mu-A\). For \(\lambda=bX/J\), \(g=b(1/J-1)/2\), define
\[
 \rho=\Re\lambda,qquad \sigma=\rho+\tfrac12\min(-m_-\Re b,m_+\Re b),
\]
and take initially zero nonnegative Volterra envelopes
\[
 L'=-\rho L+|g|m,\quad R'=-\sigma R+|g|m,\quad E'=-\sigma E+|b|mL/2.
\]
The ODE for the relative perturbed age shows that its first linear term is bounded in modulus by \(L\), the full relative change by \(R\), and the difference by \(E\). This uses the finite empirical estimates without requiring any perturbed age to be nonzero.

For real bounded \(f\) write
\[
 \mathcal E_p(f,d)=\inf_{t>0}\frac{d+\log\int_0^1p e^{tf}}{t}.
\]
The Gibbs variational inequality gives \(\int f\,d\mu\le\mathcal E_p(f,d)\). Let \(B_v(z,\mu)\) be the physical modulus action from the entropy lift, and \(D(\mu\|dr)\) the original uniform entropy. Then
\[
 B_v(z,\mu)-D(\mu\|dr)\le H_p-d
  +\frac12\int[\Re(b/J)]_+ m^2 +\int |\lambda|m L
  +\mathcal E_p\left(\psi-\int p\psi+E+R^2/2,\ d\right).              \tag{1}
\]
Indeed \(D(\mu\|dr)=d+\int\log p\,d\mu\). Expand the physical product using \(|1+w|\le\exp(\Re w+|w|^2/2)\). Its linear part is \(\int\psi\,(d\mu-p\,dr)\). Integrating the centered linear-age term by parts supplies the diagonal \(\frac12\int\Re(b/J)e^2\), after combining with the exterior pair quadratic term, and one cross term bounded by \(\int|\lambda|mL\). The remaining pointwise age error is at most \(E+R^2/2\) before integration against \(\mu\). Combining that integral with the linear field gives (1).

There is a useful second bound when \(d\) is large. If an explicit age comparison valid for every law gives \(|b\widehat J(r)|\le g_0(r)\), interval minimization over \(q\in[A-m_-,A+m_+]\) yields
\[
 B_v(z,\mu)-D(\mu\|dr)\le -\Re(zT_*)-d
 +\mathcal E_p(\log(g_0/p),d)
 -\frac12\int\min_q[(\Re b)q(1-q)].
\]
Either the constant field comparison or its rotated-projection improvement supplies \(g_0\). In particular the absolute action is bounded above by a constant independent of the law on compact nonsingular parameter and scalar domains. Entropies above a finite threshold can be discarded with a prescribed gap. On the remaining compact entropy range either estimate can be combined with bin-count-conditioned age comparisons. Near zero entropy and at the central cutoff the exact quadratic test rather than a coarse absolute scalar enclosure retains the saddle cancellation. The comparisons remain purely real variational bounds and do not require analytic continuation of a nonuniform trial density.
