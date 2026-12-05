# The terminal mark disk at zero tilt has sharp inverse-logarithmic radius

Let \(g=m-k\ge1\). At zero spectral price write \(P_{k,g}(y)=\mathbb E(1+y)^{Q_k}\), where \(Q_k\) is the number of actual surviving physical tags after the last finite horizon. For every fixed \(g\), if \(d_{k,g}\) is the distance of the nearest zero to the origin, then
\[
                    d_{k,g}\log k\longrightarrow 1.
\]
More generally, for any varying positive integer \(g=g_k\) with \(K=k/g\to\infty\),
\[
                    \limsup d_{k,g}\log K\le1.
\]
Thus a symmetric mark disk with radius bounded below independently of dimension already fails at the zero tilt of the physical model. This is an obstruction for proofs that continue the full survivor polynomial on such terminal mark disks. It does not produce a zero of the physical scalar evaluated at mark zero.

## The terminal mark integral

Write \(p=\exp(-T)\) for the common censoring time. For a constant baseline price \(a\), let \(\alpha=1-a\), and set the final mark to \(a/\alpha+w\). For a tag born at birth coordinate \(t\), integrating its independent lifetime gives the factor \(\alpha^{-1}[1+\alpha w(p/t)^\alpha]\). The \(k-1\) ordinary birth times are conditionally uniform in exponentiated coordinates, and the first tag has coordinate one. Thus, with \(C_{k,g}=B(g,k)^{-1}\),
\[
 \frac{E_k(a/\alpha+w)}{\alpha^{-k}}
 = C_{k,g}\int_0^1 p^{g-1}(1+\alpha wp^\alpha)
 \left[1-p+\alpha w\frac{p^\alpha-p}{a}\right]^{k-1}dp.
\]
The displayed identity is needed only for real \(a\) near zero; the zero-tilt specialization is exact on all finite boards,
\[
 P_{k,g}(w)=C_{k,g}\int_0^1p^{g-1}(1+wp)
          [1-p+w p\log(1/p)]^{k-1}dp. \tag{1}
\]
All polynomial coefficients are nonnegative. Consequently its maximum modulus on a centered disk is attained on the positive radius.

## Lower bound for fixed gap

Take fixed \(g\), \(L=\log k\) and \(w=c/L\). With \(t=kp\), the bracket in (1) tends after exponentiation to \(e^{-(1-c)t}\) for positive fixed \(t\). On \(|c|\le r<1\), the bracket modulus for \(t\ge1\) is at most \(1-(1-r)t/k\). For \(0<t\le1\), the powered bracket is uniformly bounded since \(t|\log t|\le1/e\). Also \(C_{k,g}k^{-g}\to1/\Gamma(g)\). Dominated convergence, uniformly on compact disks of radius \(r<1\), gives
\[
                    P_{k,g}(c/\log k)\longrightarrow (1-c)^{-g}.
\]
The positive lower bound of the modulus of this limit on each such compact disk shows \(\liminf d_{k,g}\log k\ge1\).

## Upper bound in the whole vanishing-surplus-fraction regime

Let \(L=\log K\), fix real \(c>1\), and set \(w=c/L\). The maximum of \(-p+wp\log(1/p)\) is \(wp_*\) for \(p_*=e^{-1}K^{-1/c}\). For all \(p\) in \([p_*,(3/2)p_*]\) the gain is at least \(\frac12wp_*\) for large \(K\), by the identity \(-p+wp\log(1/p)=wp_* v(1-\log v)\) at \(p=p_*v\). Taking logs in (1) and using \(C_{k,g}=g{g+k-1\choose g}\le g[e(1+K)]^g\), the upper bound is
\[
               \log P_{k,g}(w)/g \le O(1+L)+O(K^{1-1/c}/L).
\]
For the lower bound restrict the integral to the displayed interval. Its factor \(C_{k,g}\int p^{g-1}dp\) is at least \(p_*^g/2\) because \(g\ge1\), \(C_{k,g}\ge1\) and the interval has length \(p_*/2\). This loses only \(O(g(1+L))\) in the log. The powered bracket contributes at least a positive constant times \(gK^{1-1/c}/L\) in the log. Hence
\[
 \lim_{K\to\infty}\frac{\log\!\left(g^{-1}\log P_{k,g}(c/L)\right)}{\log K}
                    =h(c):=1-1/c. \tag{2}
\]
Suppose along a subsequence that \(P_{k,g}(c/L)\) has no zero on \(|c|<R\) for a fixed \(R>1\). Choose its analytic log \(H(c)=g^{-1}\log P_{k,g}(c/L)\) with \(H(0)=0\). Let \(M(r)=\max_{|c|\le r}|H(c)|\). For \(1<r<s<R\), the Borel–Carathéodory inequality yields
\[
       H(r)\le M(r)\le \frac{2r}{s-r}\sup_{|c|\le s}\Re H(c)
                  =\frac{2r}{s-r}H(s).
\]
By (2) and \(s\downarrow r\), \((\log M(r))/\log K\to h(r)\). Each of the functions of \(\log r\) on the left is convex by Hadamard's three-circles theorem. But \(h(e^s)=1-e^{-s}\) is strictly concave on \((0,\log R)\), an impossibility. This proves the upper bound.

## Critical window at fixed gap

There is also an explicit crossover function. Let \(s>0\) be the solution of \(se^s=k\). For fixed \(g\), locally uniformly for complex \(t\),
\[
 s^{-g}P_{k,g}\!\left(\frac1{s-t}\right)\ \longrightarrow\
       \frac1{\Gamma(g)}\int_0^\infty x^{g-1}e^{x(t-\log x)}dx.
\]
Indeed set \(p=sx/k\) so the bracket in (1) is \(1+k^{-1}x\,s(t-\log x)/(s-t)\). This gives the stated pointwise limit. If \(|t|\le M\) and \(s>2M+1\), then for all \(x\ge1\), using \(|1-p+w p\log(1/p)|\le1-p+|w|p\log(1/p)\) and \(|w|\le1/(s-M)\), the powered bracket is bounded by \(\exp((1-1/k)x\,s(M-\log x)/(s-M))\). Once \(\log x\ge2M+2\), this is at most \(\exp(-x\log x/4)\). On smaller \(x\) it is uniformly bounded and \(|1+wp|\le2\). These estimates justify uniform dominated convergence. No critical-function zero estimate is used for the preceding sharp-radius result.
