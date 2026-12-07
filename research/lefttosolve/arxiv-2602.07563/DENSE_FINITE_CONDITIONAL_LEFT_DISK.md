# Finite balanced partitions at the complex pressure cutoff

On the balanced family \(m=n=2k\) put \(v=2u\). Let \(T(v)\) be the terminal time of the analytic trajectory of DENSE_LIMIT_LEFT_HALF_DISK.md. The finite conditional partition at \(T(v)\), including the exponential overshoot normalization \(v^k\), has a uniform saddle expansion with a nonzero prefactor on \(\Re v\le0,\ |v|\le2\). In particular it is nonzero there for all sufficiently large \(k\). The physical transform integrates the conditional partitions against \(k e^{-kT}\,dT\). Its nonvanishing requires separate control of that integral.

## Conditional representation

Put \(L=1/2,\ p(dx)=dx/L\) on \([0,L]\). Use the pressure variables
\[
 X=1-x,\quad Y=1/2+y,\quad E=X-vf,\quad D=Y-vg,\qquad
 t'=(YE)^{-1},\quad t(0)=0,\quad T=t(L).
\]
Here \(f(x)=\int_x^L dr/Y(r)\) and \(g'=y'/X=D/(YE)\), with \(g(0)=0\). Analytic continuation from positive \(v\) gives the identities of the four-scalar ODE on the entire parameter set. Let \(A=1-2x,\ B=1-2y\), and write \(dt=t'(x)\,dx\).

Write \(\mathcal Z_k(v,T)=v^k Z_{k,v}(T)\), where the unnormalized cube integral \(Z_{k,v}(T)\) is that of DENSE_INTERIOR_VARIANCE_TUBE.md. It has an entire continuation in \((v,T)\). Indeed each \(V\) integrates over \(0\le V\le U\) or contributes the explicit overshoot \(e^{-vU}/v\) on \(V\ge U\). After multiplying by \(v\) per site, choose the overshoot sites, order all remaining \(U,V\) variables on \([0,T]\), and scale each resulting simplex to the unit interval. The exponent is linear on each ordering simplex.

At fixed \(U\)-quantile \(x\), define the complex conditional law of the \(M\)-quantile by
\[
 K_x(dz)=\frac{D(x)}{Y(x)}\,\delta_x(dz)
        +\frac{v}{Y(x)}g'(z)\mathbf1_{0<z<x}\,dz .                    \tag{1}
\]
Its total mass is one. For \(r<x\) its tail is \(1-vg(r)/Y(x)\), and for \(r>x\) the tail vanishes. For positive \(v\) the one-site Gibbs density is proportional to \(f_{\rm old}(U)e^{-vV}g_{\rm old}(\min(U,V))\). In the notation of DENSE_BALANCED_LIMIT_ODE.md the truncated integral is \(H=2Y/v\), and its endpoint overshoot is \(S=2D/v\). Indeed \(H'/H=Y'/Y\) in time, \(H(0)=1/v\), and \(S/H=D/Y\). The cumulative mass below \(r<x\) after conditioning on \(x\) is therefore \(vg(r)/Y(x)\). Also \(f_{\rm old}=E/E(0)\), so the normalized \(U\)-quantile density is exactly 2 and the one-site partition times \(v\) is \(1/E(0)\). In particular \(\int K_x([r,L])p(dx)=B(r)\) almost everywhere.

Let \(x_1,\dots,x_k\) be independent real uniform samples from \(p\). Write \(p_k=k^{-1}\sum_i\delta_{x_i}\), \(e(r)=p_k([r,L])-A(r)\), and \(\ell_e(z)=\frac12\int_0^z e\,dt\). Adding and subtracting both one-site mean fields in the pair interaction, including its diagonal terms, gives
\[
 \mathcal Z_k(v,T(v))
 =E(0)^{-k}\exp\left(-\frac{k}{2}\int A B\,dt\right)
 \mathbb E\left[
 e^{-k\int e B\,dt/2}\prod_{i=1}^k K_{x_i}(e^{\ell_e})\right].         \tag{2}
\]
The expectations over the \(x_i\) use a positive measure independent of \(v\). The \(M\)-labels use finite complex measures with uniformly bounded total variation. Equation (2) continues from small positive \(v\) by the identity theorem. The finite-sample integrands extend holomorphically with integrable bounds on every compact parameter neighborhood at each fixed \(k\). This argument avoids any requirement to order points on a complex contour.

## Uniform bound on the empirical correction

Write \(d=\|e\|_\infty\le1\), \(\tau(r,x)=\tfrac12\int_r^x |t'|\). Set
\[
\begin{aligned}
 b_j(x)&=\frac{|v|}{|Y(x)|}\int_0^x |g'(r)|e^{\tau(r,x)}
                \tau(r,x)^j\,dr,\qquad j=1,2,\\
 H_0&=\int_0^L |t'(r)|\left(
     \left|\frac{D(r)}{Y(r)}\right|+
     |v g(r)|\int_r^L\left|\frac{y'(x)}{Y(x)^2}\right|dx\right)dr,\\
 C_0&=\frac12\left[H_0+\sup_x\{b_1(x)^2+b_2(x)\}\right].
\end{aligned}                                                            \tag{3}
\]
The modulus of the bracketed integrand in (2) is bounded by \(\exp(C_0 k d^2)\). Factor \(e^{\ell_e(x)}\) from \(K_x(e^{\ell_e})\) and write the remaining factor as \(1+z\). Then \(|z|\le d b_1(x)\) and
\[
 |z-K_x(\ell_e-\ell_e(x))|\le d^2 b_2(x)/2.
\]
Only the integral part of (1) contributes to the differences. Use \(|1+z|\le\exp(\Re z+|z|^2/2)\). After multiplication, the first-order exponent and the subtraction in (2) give
\[
 \frac k2\int e(r)\left[\int_{x\ge r}
       (1-vg(r)/Y(x))(p_k-p)(dx)\right]dt(r).
\]
Integration by parts in \(x\) expresses the bracket as
\[
 e(r)D(r)/Y(r)+v g(r)\int_r^L e(x)y'(x)/Y(x)^2\,dx.
\]
Endpoint choices at sample atoms have no effect on the outer integral. This gives the asserted bound.

The deterministic checker dense_left_certificate.py (immutable 0d470434976e9d0023d2589cb5cea7fe450238d1) encloses \(C_0<1.48\) and \(\int|dt|<1.04\) on the entire closed half disk. Its method is recorded below. The sharp Dvoretzky–Kiefer–Wolfowitz inequality \(\Pr(\sqrt{k}d>z)\le2e^{-2z^2}\) gives uniform integrability with a strict power margin.

## Gaussian limit with nonzero determinant

Let \(W_k=\sqrt{k}e\). Its uniform empirical process converges to a Brownian bridge \(W\) at time \(2x\), up to sign. For bounded \(w\) put
\[
\begin{aligned}
 Q(w)={}&\frac12\int w(r)\left[
     w(r)D(r)/Y(r)+v g(r)\int_r^L w(x)y'(x)/Y(x)^2\,dx\right]dt(r)\\
 &+\frac12\int [K_x(\ell_w^2)-K_x(\ell_w)^2]\,p(dx).
\end{aligned}
\]
The bracketed integrand in (2) converges in law to \(\exp Q(W)\). On \(\|W_k\|_\infty\le M\) the single-site exponential and its origin logarithm can be expanded to second order with total remainder \(O_M(k^{-1/2})\). The first-order terms have the exact form already displayed. The quadratic average initially integrates against \(p_k\). It converges to the displayed integral since \(p_k\) converges weakly to \(p\) and empirical-process convergence to a continuous path is uniform in a Skorohod realization (using the customary right-continuous version). In detail \(w\mapsto\ell_w\) is continuous in sup norm, and \(x\mapsto K_x(\ell_w^2)-K_x(\ell_w)^2\) is continuous for continuous \(w\), with sup-norm continuous dependence on \(w\) on bounded sets. The same reasoning works along any convergent parameter sequence. The moment margin from (3) upgrades convergence in law to convergence of expectations, uniformly on the compact parameter domain.

These Gaussian expectations cannot vanish. Write \(Q(w)=\int w(s)w(r)\,\mu(ds,dr)\) for a finite complex measure of uniformly bounded total variation. Such a measure results by expanding the diagonal term and the displayed integrals of products of evaluations against bounded measures on a compact interval. Directly from the drift and quadratic estimates in (3),
\[
                 \Re Q(w)\le C_0\|w\|_\infty^2
\]
for every real continuous \(w\). For the second term use \(\ell_w(z)-\ell_w(x)\) in its variance, bounding the two pieces by \(b_2(x)\|w\|_\infty^2\) and \(b_1(x)^2\|w\|_\infty^2\).

Piecewise-linear grid interpolation \(W_N\) satisfies \(\|W_N\|_\infty\le\|W\|_\infty\) and converges uniformly almost surely. The limit bridge inherits the DKW tail. Finite Gaussian integration gives \(\mathbb E e^{Q(W_N)}=\det(I-2B_N)^{-1/2}\), with branch chosen by continuation from zero. Here \(B_N\) is the complex symmetric quadratic matrix in independent standard normals. Integrability of \(e^{\Re Q(W_N)}\) ensures that \(I-2\Re B_N\) is positive definite. Every evaluation of \(W_N\) has coefficient vector of Euclidean norm at most \(1/2\), since its variance is at most \(1/4\) by interpolation and Cauchy–Schwarz. Integrating the resulting rank-one matrices against \(\mu\) gives \(\|B_N\|_1\le\|\mu\|_{\rm TV}/4\) in trace norm. Therefore \(|\det(I-2B_N)|\le\exp(2\|B_N\|_1)\). Dominated convergence preserves the uniform positive lower bound on \(|\mathbb E e^{Q(W)}|\). This proves the expansion in (2) with prefactor \(\mathbb E e^{Q(W)}+o(1)\) and the conditional zero-free conclusion. The strict certificate margins and continuity give the same conclusion on a small open thickening.

## Certificate details

Use 64 by 64 parameter squares, reflection in the real axis and exclusion only of squares whose nearest corner lies beyond \(|v|=2\). The space grid has 128 equal intervals. The contraction manuscript uses \(w=x(L-x)\), \(h=y-x\), \(a_0=1/2+x\). Its map for \(q=h/w\) is
\[
 \mathcal M(q)=M\{F(G-V)-U[G+q(L-x)/X-V]\},\qquad
 M=v/(1-v f_0/X).
\]
Here \(f_0=-\log a_0,\ F=f_0/(L-x),\ G=-\log(X)/x\), and
\[
 U=(L-x)^{-1}\int_x^L h/[a_0(a_0+h)],\qquad
 V=x^{-1}\int_0^x h/X^2.
\]
A floating midpoint iteration provides arbitrary trial constants \(c_j\). For every represented \(v\) the script proves invariance of the sup-norm ball of radius \(3/8\) about this piecewise constant \(c\), by bounding the residual plus \(3/8\) times the derivative bound at each output coordinate. The latter bound is
\[
 |M|\left[F V_0+U_1|G+q(L-x)/X-V|
     +|U|((L-x)/X+V_0)\right],
 \quad V_0=x^{-1}\int_0^x w/X^2,\quad
 U_1=(L-x)^{-1}\int_x^L w/|a_0+h|^2 .
\]
These inequalities give a strict contraction on the smaller ball. The ball lies within norm four, where the original global contraction identifies the fixed point for the required \(v\). Both contraction proofs work for bounded measurable profiles. Uniqueness there agrees with the continuous solution obtained by iteration from zero.

The real interval arithmetic rounds outwards using IEEE binary64 nextafter for the basic operations. The noncertified midpoint transcendentals only select the trial constants. The script bounds right or left cell averages using prefix or suffix sums and enclosures of the partially covered edge cell from the hull of the two adjacent full-cell averages. It uses \(e^\tau\le(1-\tau/2)^{-2}\) for \(0\le\tau<1\). For cumulative sums of at most 128 double entries the absolute error of the average is bounded by \(2^{-43}\) times the maximal absolute entry, plus \(10^{-290}\) for underflow, by the product bound on successive rounding errors. Positive integral sums use the same relative safety margin.
