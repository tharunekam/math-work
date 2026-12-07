# First-order mass carried by paired prime approximants

Suppose the ordinary totient-ratio distribution has a finite positive derivative \(L\) at \(x\in(0,1)\). Put \(H=x/h\), \(P=H^3\), and let \(\nu_P\) be the law of the random product through \(P\). Each of its two half-windows of width \(h\) at \(x\) has mass \(Lh+o(h)\). Indeed the independent tail has expected loss \(O(P^{-1})\), so the probability of loss exceeding \(\epsilon h\) is \(O_\epsilon(h^2)\). Enlargement and contraction by \(\epsilon h\), followed by \(\epsilon\downarrow0\), prove the assertion.

For every parent pattern \(m\) through \(P\) with \(r_m=\varphi(m)/m>x\), set \(q=r_m/(r_m-x)\). Add previously unused primes \(p_1=q+u>q\) and \(p_2\le P\). The inverse parameter after the first prime is \(y=q+q(q-1)/u\). All estimates below sum over every parent and every permitted prime. Multiple representations of one terminal pattern give an upper bound.

**Fixed first-prime band.** Fix \(\theta\in(0,1)\), constants \(0<c<C\), and require \(cq^\theta\le u\le Cq^\theta\). Retain all second primes for which \(r_{mp_1p_2}\in[x-h,x+h]\), subject to \(hy/x\le c_0<1\) and \(hy^2/x\ge c_1>0\). Their total prefix mass is

\[
O_{x,L,\theta,c,C,c_0,c_1}\!\left(h\,\frac{\log\log H}{\log H}\right)=o(h).
\]

For \(q\in[Q,2Q]\) write \(Y=Q^{2-\theta}\); then \(y\asymp Y\). The first-prime odds sum is \(O(Q^{\theta-1}/\log Q)\) by Brun–Titchmarsh. The exact residual is \(r_{mp_1}(p_2-y)/(yp_2)\). Consequently \(p_2\asymp Y\) and its permissible interval has length \(O(hY^2/x)\). Its odds sum is \(O_x(hY/\log(2+hY^2/x))\) by the same upper sieve, using the integer count for bounded interval lengths. Multiplying the two estimates gives \(O_x(hQ/(\log Q\log(2+Y^2/H)))\).

The parent weights \(W_P(m)=\prod_{p\le P}(1-1/p)/\varphi(m)\) in a \(Q\)-bin sum to \(O_{x,L}(1/Q)\). Indeed their ratios lie between \(x+c_x/Q\) and \(x+C_x/Q\). The independent tail has expected loss \(O(1/(P\log P))\); since \(q<p_1\le P\), with probability tending to one its loss is smaller than \(c_x/(2Q)\). The ordinary derivative bounds the resulting full annulus. Each terminal pattern has weight \(W_P(m)/((p_1-1)(p_2-1))\). Sum over the dyadic \(Q\) with \(Y^2/H\gg1\) and \(Y/H\ll1\). Here \(\log Q\asymp\log H\), and \(\log(2+Y^2/H)\) grows linearly in the dyadic index above the first bin. The reciprocal sum is \(O(\log\log H)\). In a single bin at the natural affine-obstruction scale \(h\asymp_x Y^{\gamma-2}\), with \(0<\gamma<1\), the bound improves to \(O(h/(\log H)^2)\).

**All first-prime bands and nearest second primes.** Fix \(17/30<\theta_0<\theta_1<1\). Allow \(q^{\theta_0}\le u\le q^{\theta_1}\), and take the strictly following prime to \(y\) for an upper child, or the strictly preceding prime for a lower child. On either side separately, the union of all such terminal patterns with \(y\ge\sqrt H\) has mass at most

\[
 \left(\frac{L}{2}\log\frac{2-\theta_0}{2-\theta_1}+o(1)\right)h .
\tag{1}
\]

The bound holds even before imposing a terminal-window restriction. Its coefficient is below \(0.181L\). It controls first-order mass on the affine construction's natural scale, including every first-prime band above the short-interval PNT threshold and below any fixed exponent less than 1.

To prove (1), write \(b_i=2-\theta_i\). Uniformly for large \(q\), \(y=(1+o(1))q^2/u\) and \(p_2=(1+o(1))y\) by the ordinary PNT. Thus the pair odds for either sign are at most \((1+o(1))u/q^3\). The constraint \(y\ge\sqrt H\) gives \(u\le(1+o(1))q^2/\sqrt H\), and forces \(q\ge (1+o(1))H^{1/(2b_0)}\). Put \(V=\min(q^{\theta_1},(1+o(1))q^2/\sqrt H)\). If \(V<q^{\theta_0}\) the sum is empty. Otherwise the short-interval PNT gives, uniformly,

\[
 \sum_{q<p\le q+V}(p-q)=(1+o(1))\frac{V^2}{2\log q}.
\]

For partial summation, use the PNT down to \(q^{\theta'}\) with \(17/30<\theta'<\theta_0\), bounding the omitted initial part trivially. For \(V>q^{0.99}\), the short-interval result through \(q^{0.99}\) extends by partition into intervals of length comparable to \(q^{0.98}\). In particular the odds over a fixed parent are bounded by \((1+o(1))q/(2H\log q)\).

For \(q\ge B=H^{1/(2b_1)}\) instead use \(V\le q^{\theta_1}\), giving \(O(q^{2\theta_1-3}/\log q)\) per parent. The dyadic parent-weight estimate above bounds this whole range by \(O(B^{2\theta_1-4}/\log B)=o(h)\). In the remaining range \(A=(1+o(1))H^{1/(2b_0)}\le q\le B\), integrate \(q/\log q\) against the distribution of the parent offsets \(v=r_m-x=x/(q-1)\). Uniformly there, \(\nu_P([x,x+v])=(L+o(1))v\). This follows by coupling with the full law as above, since \(1/(Pv)=o(v)\) uniformly even at the smallest \(v\) in this range. Partial summation against this cumulative law has endpoint errors \(O(1/\log A)\) and gives

\[
 \int_{A\le q\le B}\frac{q}{\log q}\,d\nu_P
 = Lx\int_A^B \frac{q\,dq}{(q-1)^2\log q}+o(1)
 = Lx\log(b_0/b_1)+o(1).
\]

Division by \(2H\) proves (1). The PNT input above \(17/30\) is Guth–Maynard, Corollary 1.3. [Guth and Maynard](https://doi.org/10.4007/annals.2026.203.2.6)

**Remaining arithmetic question.** Under a positive derivative, each half-window would need at least \(\bigl(1-\tfrac12\log(b_0/b_1)-o(1)\bigr)Lh\) from patterns outside the corresponding nearest-prime family in (1). For \(y<\sqrt H\), a hit requires a prime within \(O(y^2/H)\) of \(q+q(q-1)/u\), which can be much less than one. The estimates above leave such alignments, and patterns with other first or second primes, uncontrolled. They show why summing siblings in the paired construction's natural bands does not force first-order oscillation.
