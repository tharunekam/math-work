# The spectral log determinant and the law of logarithmic moduli

For the positive holding pivots \(\alpha_{iq}\), \(1\le q\le i\le k\), and the \(N=k(k-1)/2\) reciprocal numerator roots \(\lambda_j\), the original determinant satisfies
\[
 \prod_{j=1}^N\lambda_j
 =\frac{(m)_k(n)_k}{k!}\left(\frac{k}{mn}\right)^k
    \prod_{i=1}^k\prod_{q=1}^i
       \frac{mnq}{k(m-i+q)(n-k+i)}>0 .
\]
Here \((m)_k\) is a falling factorial. Write \(a=k/m,\ b=k/n\). Uniformly over all board shapes \(m,n\ge k\), as \(k\to\infty\),
\[
 \frac{1}{N}\sum_j\log|\lambda_j|
   =-\frac32-L(a)-L(b)+\frac{\log k}{k}+O(k^{-1}),
 \quad
 L(a)=2\int_0^1(1-x)\log(1-ax)\,dx.
\]
The finite-size term \((\log k)/k\) has coefficient exactly one for every aspect pair. In particular the limiting geometric mean is \(e^{-1/2}\) for square boards and \(e^{-3/2}\) when \(m/k,n/k\to\infty\). Jointly with the [ordinary Wasserstein bound](unbounded-spectral-transport.md) and the [exterior zero-free estimate](exterior-zero-free.md), this identity gives convergence of every fixed absolute logarithmic moment, and a uniform quantitative transport estimate below.

## Evaluating the determinant

For the original polynomial denominator \(D(u)=\prod_{i,q}(1-\alpha_{iq}u)\), write \(P(u)=F(u)D(u)=\prod_j(1-\lambda_j u)\), including common factors. On the negative real axis, \(s^k F(-s)\to A_0=|\mathcal M|(k/mn)^k\) by the independent-edge overlap estimate in the [exterior proof](exterior-zero-free.md). The number of matchings is \(|\mathcal M|=(m)_k(n)_k/k!\). Comparing the highest coefficients at \(u=-s\) proves the exact determinant identity, including its positive sign. Further,
\[
 k!/k^k\ \le\ A_0\ \le\ k^k/k!.
\]
This follows since \((m)_k/m^k\) increases from \(k!/k^k\) to one for integer \(m\ge k\), and likewise in \(n\). In particular \(|\log A_0|\le Ck\).

Write \(x=i/k,\ y=(i-q)/k\). Each pivot is \((x-y)/[(1-ay)(1-b+bx)]\). Its numerator contributes
\[
 U_k=\sum_{q=1}^k(k-q+1)\log(q/k)
     =\sum_{r=1}^k\log(r!/k^r)
     =-\tfrac34k^2+\tfrac12 k\log k+O(k).
\]
Indeed Stirling's estimate with bounded error gives summands \(r\log(r/k)-r+\frac12\log r+O(1)\). The bounded variation of \(t\log t\) on \([0,1]\) gives \(\sum_r r\log(r/k)=k^2\int_0^1t\log t\,dt+O(k)=-k^2/4+O(k)\). Also \(\sum_r r=k^2/2+O(k)\) and \(\sum_r\log r=k\log k+O(k)\).

The two denominator contributions are \(V_k(a),V_k(b)\), where
\[
 V_k(a)=\sum_{j=0}^{k-1}(k-j)\log(1-aj/k)=\tfrac12 k^2L(a)+O(k)
\]
uniformly. Here \(g_a(t)=(1-t)\log(1-at)\) has zero continuous endpoint values, is nonpositive with \(\|g_a\|_\infty\le1/e\), and is convex: \(g_a''(t)=2a/(1-at)-a^2(1-t)/(1-at)^2\ge0\). Thus its variation is at most \(2/e\), also when \(a=1\). The first coordinate uses \(j=i-q\), the second \(j=k-i\). Dividing \(\log A_0+U_k-V_k(a)-V_k(b)\) by \(N\) proves the asymptotic. Direct integration gives
\[
 L(a)=a^{-1}-\tfrac32+\frac{(1-a)^2}{a^2}\log(1-a)
 \quad(0<a<1),\qquad L(0)=0,\qquad L(1)=-\tfrac12 .
\]
For the continuous reference \(Z=(X-Y)/[(1-aY)(1-b+bX)]\), where \((X,Y)\) is uniform on \(0\le Y\le X\le1\), the marginal laws of \(X-Y,Y,1-X\) all have density \(2(1-s)\) on the unit interval. Therefore \(\mathbb E\log Z=-3/2-L(a)-L(b)\) exactly.

## Transportation of the logarithmic moduli

Let \(Z_k\) be uniform on the multiset of \(|\lambda_j|\). For any fixed \(1\le p<\infty\),
\[
 W_p\bigl(\mathcal L(\log Z_k),\mathcal L(\log Z)\bigr)
 \le C_p\,\frac{\log(2k)}{k^{1/(2p)}} .
\]
For \(p=1\) use a coupling with \(\mathbb E|Z_k-Z|\le D=C\log^2(2k)/k\) given by contracting the complex-plane distance to moduli. Since \(Z\ge X-Y\), \(\Pr(Z\le u)\le2u\). For \(t>0\) the function \(v\mapsto\log\max(v,t)\) is \(1/t\)-Lipschitz, so
\[
 \mathbb E(\log Z_k-\log Z)^+
 \le D/t+\mathbb E\log^+(t/Z)
 \le D/t+2t.
\]
Set \(t=\sqrt D\). The difference of the two logarithmic means is \(O(\log(2k)/k)\) by the determinant identity. Subtracting it from twice the positive part yields the claimed first absolute transport bound in this very coupling. In particular it accounts for eigenvalues close to zero.

The exterior result implies \(Z_k>1/(12k^2)\); the [centered origin disk](uniform-complex-tilt.md) gives \(Z_k\le C\sqrt k\) for large \(k\). Thus \(|\log Z_k|\le C\log(2k)\). On \(Z\ge k^{-4}\), raise the first absolute-moment bound by using \(|\log Z_k-\log Z|^{p-1}\le C_p\log^{p-1}(2k)\). On the complementary event use \(\Pr(-\log Z>x)\le2e^{-x}\); its contribution to the \(p\)-th moment is \(O_p(k^{-4}\log^p(2k))\) by integration. Taking \(p\)-th roots proves the result. Because the continuous laws have uniformly exponential left tails and \(Z\le1\), all their absolute logarithmic moments are bounded, and this coupling gives convergence of the corresponding finite-board moments.
