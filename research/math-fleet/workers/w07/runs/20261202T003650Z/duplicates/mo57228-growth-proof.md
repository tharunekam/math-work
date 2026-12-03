# Sharp growth of the norm ratio in MathOverflow 57228

For \(1<p<q<\infty\), let \(K_n(p,q)\) be the best constant in
\[
\frac{\lVert z\rVert_q}{\lVert z\rVert_p}
\le K_n(p,q)\left\lVert\frac zy\right\rVert_\infty
\frac{\lVert y\rVert_q}{\lVert y\rVert_p},
\]
where \(n\ge2\) and \(y,z\) are strictly positive probability vectors. Then
\[
c_{p,q} n^e \le K_n(p,q)\le n^e,\qquad
e=\frac{(p-1)(q-p)}{p^2(q-1)},\qquad
c_{p,q}=\frac{1}{3^{1+1/q}2^{2/p+e}}.
\]
In particular the sharp growth for \(p=2,q=3\) is \(n^{1/8}\). This determines the asymptotic order specified in the registered theorem. The exact optimal finite-dimensional constant is a separate question. [Original question and author's comment on growth](https://mathoverflow.net/questions/57228/a-norm-ratio-inequality)

### Upper bound

Write \(W_r=\lVert w\rVert_r,\ Y_r=\lVert y\rVert_r\). Given normalized \(z,y\), set \(L=\max_i z_i/y_i\) and \(w=z/L\). Then \(w\le y\) coordinatewise and the ratio whose supremum is \(K_n\) equals
\[
R=\frac{W_1W_qY_p}{Y_1Y_q W_p}.
\]
Let \(\alpha=(q-p)/(p(q-1))\) and \(\delta=1-1/p\), so \(1/p=\alpha+(1-\alpha)/q\) and \(e=\alpha\delta\). Hölder's inequality gives \(Y_p\le Y_1^\alpha Y_q^{1-\alpha}\). Domination implies \(Y_1\ge W_1\) and \(Y_q\ge W_q\). Hence
\[
R\le \frac{W_1^\alpha W_q^{1-\alpha}}{W_p}
\le n^{\alpha\delta},
\]
using \(W_1\le n^\delta W_p\) and \(W_q\le W_p\).

### Lower bound

Put \(N=n-1\), \(A=(p-1)/(p(q-1))\), \(\beta=qA\), \(\varepsilon=N^{-1/p}\), \(t=N^{-A}\), and \(m=\lfloor N^\beta\rfloor\). Since \(0<A<1/p\), \(0<\beta<1\), and \(N\ge1\), one has \(1\le m\le N,\ m\ge N^\beta/2,\ \varepsilon\le t\). Form two vectors of length \(n\): \(w\) has a first entry 1 and \(N\) entries \(\varepsilon\); \(y\) has a first entry 1, \(m\) entries \(t\), and \(N-m\) entries \(\varepsilon\). After separately normalizing by \(W_1\) and \(Y_1\), these vectors are strictly positive and all coordinates are less than 1. The ratio of their first coordinates is \(Y_1/W_1\), the maximum coordinate ratio. Their normalized objective is therefore exactly the \(R\) above.

The identities \(\beta-A=\delta\) and \(\beta/p-A=e\) now give
\[
\begin{aligned}
W_1&\ge N^\delta,& Y_1&\le1+N^{\beta-A}+N^{1-1/p}\le3N^\delta,\\
W_q&\ge1,&Y_q^q&\le1+N^{\beta-qA}+N^{1-q/p}\le3,\\
W_p^p&=2,&Y_p&\ge m^{1/p}t\ge2^{-1/p}N^e.
\end{aligned}
\]
Thus \(R\ge N^e/(3^{1+1/q}2^{2/p})\). Since \(N\ge n/2\), the claimed lower bound follows, including \(n=2\).

### Source review

Kontorovich's 2013 article proves a separate inequality for the ratio \(\lVert xy\rVert_\infty/\lVert xy\rVert_2\) under \(x\) in a simplex and \(y_i\ge1\). Its stated theorem does not establish the dimension exponent for the finite \(p,q\) inequality here. [Kontorovich, Analysis and Applications 11 (2013), 1350026](https://doi.org/10.1142/S0219530513500267)

This is an independent derivation. Historical project proofs must be checked before making a priority claim.
