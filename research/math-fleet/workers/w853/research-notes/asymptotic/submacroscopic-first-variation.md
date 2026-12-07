# A sharp first-variation law for every submacroscopic displacement

Retain the finite matrices and definitions of bounded-displacement-uniform-comparison.md (tree bf1b708bc77cd47612396dad4ef78dc83260c1a1), and translate the continuous natural scale \(w\) to \([0,1]\). For \(P_d=\sum_{j\le d}(f(j)-j)\) put
\[
 \mu_{n,f}=\frac2L\sum_{d=1}^{n-2}P_d\,\delta_{d/n},\qquad
 K(x)=-\frac{d}{dx}\int_0^{1-x} w(y)w(y+x)\,dy .
\]
Here the delta in the definition of \(\mu\) denotes a point mass, and \(L=\sum(f(d)-d)^2\) is assumed positive. The measure has mass one by the prefix-sum identity. For every sequence of nonidentity band permutations with \(q=L/n^2=o(n)\),
\[
 \frac{\log(\operatorname{per}A/\operatorname{per}D)}{q}
   =\int_0^1 K(x)\,d\mu_{n,f}(x)+o(1).
\]
The function \(K\) is continuous on the closed interval with its one-sided derivatives at the ends. Its minimum is \(1/s^2=1.170915412\ldots\), attained exactly at 0 and 1, where \(s\) is the endpoint reciprocal of the natural continuum scale from natural-path-limit.md. Thus the ratio tends to this minimum if and only if for every fixed \(\epsilon\in(0,1/2)\) the \(P\)-weight in \([\epsilon,1-\epsilon]\) tends to zero. In particular for any fixed \(Q>0\) the limiting minimum over all nonidentity \(q\le Q\) is \(1/s^2\). Swapping labels 1 and 2, or swapping \(n-2\) and \(n-1\), gives two explicit matching sequences with \(L=2\).

## Absolute scaling error at the natural trial vector

Write \(u_i=(U_0)_{ii},\ S'=U_0 A U_0=S_0+D'\), and \(d=S'\mathbf1-\mathbf1\). The coarse natural estimates \(u_i=O(1/n),\ |u_{i+1}-u_i|=O(n^{-2})\) imply
\[
 |d_i|\le C\,\frac{P_{i-1}+P_{n-i}}{n^2}+\frac{CL}{n^3}.
\]
Use \(P_0=P_{n-1}=0\) and Abel summation separately on \(\sum_{j=1}^{i-1}\delta_j u_{i-j}\) and \(\sum_{j=1}^{n-i}\delta_j u_{i+j}\), then multiply by \(u_i\). Boundary partial sums have size \(P_{i-1}\) or \(P_{n-i}\), while the other terms use \(\sum P_j=L/2\). In particular
\[
 \frac{\|d\|_2^2}{q}\le C\left(\frac{\max P_j}{n^2}+\frac L{n^3}\right)
 \le C\left(\sqrt{\frac L{n^3}}+\frac L{n^3}\right)=o(1)
\]
by \(\max P_j\le\sum|\delta_j|\le\sqrt{nL}\).

Let \(V=UU_0^{-1},\ z_i^*=\log V_{ii}\). For \(q=o(n)\) the bounded-displacement proof of \(\|V-I\|_{\rm op}=O(\sqrt{q/n})\) still applies: each raw row's absolute error is \(O(\sqrt{q/n})=o(1)\), preserving a fixed overlap. Also \(\|D'\|_F=O(\sqrt{q/n})=o(1)\). Consider
\[
 \Phi(z)=\tfrac12\sum_{ij}S'_{ij}e^{z_i+z_j}-\sum_i z_i .
\]
Its stationary point \(z^*\) is the minimum and \(\nabla\Phi(0)=d\). Its Hessian at 0 is \(\operatorname{diag}(S'\mathbf1)+S'\), with smallest eigenvalue at least \(1-\|B_0\|_{\rm op}-o(1)\) for \(B_0=J-S_0\). The natural spectral gap from the previous paper is independent of \(n\). Along \([0,z^*]\) the quadratic form is the sum of \(S'_{ij}(h_i+h_j)^2e^{z_i+z_j}/2\). Its weights are nonnegative and its exponential factors are uniformly at least \(1/2\) for large \(n\). Hence it stays bounded below by a fixed multiple of the identity. Taylor's lower inequality gives \(0\le\Phi(0)-\Phi(z^*)\le C\|d\|_2^2\). Evaluating at the endpoints gives exactly
\[
 2(\Phi(0)-\Phi(z^*))=u^T(A-D)u-\log(\operatorname{cap}A/\operatorname{cap}D).
\]
Consequently the capacity log ratio differs from \(u^T(A-D)u\) by \(o(q)\).

## Stochastic factor on the larger range

For bounded \(q\), the signed comparison in bf1b708bc77cd47612396dad4ef78dc83260c1a1 gives \(\log H(S)-\log H(S_0)=o(q)\). The proof covers any fixed upper bound \(Q\) on taking the complex radius \(2\max(1,\sqrt Q)/\sqrt q\). For \(q\to\infty,\ q=o(n)\), use the endpoint majorant \(G=B_0+C_\Delta\) in that paper. The same circulant calculation gives \(\|G\|_F\le\beta_0+O(\sqrt{q/n})\le\beta<1,\ \operatorname{tr}G=O(1+\sqrt q)\), and the centered PSD blocks \(G\pm(J-S)\). The estimates use only \(\sqrt{q/n}=o(1)\) and remain valid. In particular the rank-one scale term contributes \(O(q/n)\) to the Frobenius norm and \(O(q/n^2)\) on the diagonal, both absorbable here. For fixed \(a>1\) with \(a\beta<1\), the centered ESP bound gives
\[
 1\le H(S)\le1+7\sum_{k\ge1}\sqrt k\,h_k(G)
 \le C_a\prod_i(1-a\lambda_i(G))^{-1}
 \le\exp(O_{\beta,a}(1+\sqrt q)).
\]
The lower inequality is van der Waerden; the last is convexity of \(-\log(1-a\lambda)\). Since \(\log H(S_0)=O(1)\), the desired stochastic error follows. Combining the bounded and diverging subsequence cases proves it for every \(q=o(n)\).

## Limit of the lag and its strict minimum

For \(A_d=\sum_{i\le n-d}u_i u_{i+d}\), summation by parts gives \(u^T(A-D)u=2\sum P_d(A_d-A_{d+1})\). With \(a_i=nu_i\) the exact scaled lag difference is
\[
 n^2(A_d-A_{d+1})
 = a_{n-d}a_n+\sum_{i\le n-d-1}a_i(a_{i+d}-a_{i+d+1}).
\]
By the midpoint scale approximation in positive-natural-correction.md (tree f7ac443891fed4bd048f9b080d2d695d496ceb42), \(a_i=w((i-\tfrac12)/n)+O(n^{-2})\) uniformly. Taylor expansion and midpoint summation therefore identify the right side with
\[
 w(1-d/n)w(1)-\int_0^{1-d/n}w(y)w'(y+d/n)\,dy+O(1/n)
 =K(d/n)+O(1/n)
\]
uniformly in \(d\). The weighted probability sum proves the first-variation law.

Set \(m=w(0)=w(1)=1/s\). The function \(z=w-m\), extended by zero off \([0,1]\), is nonnegative, symmetric about \(1/2\), strictly positive inside, and nondecreasing to its central maximum. Its autocorrelation \(C_z(t)=\int z(y)z(y+t)\,dy\) is nonincreasing for \(t\ge0\): use layer cake and the decreasing intersection lengths of two centered intervals as one is translated. Its derivative exists for \(0<t<1\) by differentiating the integral on its support. The constant and mixed parts give
\[
 K(t)=m^2+2m z(1-t)-C_z'(t)>m^2,\qquad 0<t<1 .
\]
At \(t=0\), \(\int_0^1 ww'=0\) by reflection; at 1 the integral has zero length. Thus both endpoint values equal \(m^2\). Continuity and compactness yield the stated concentration equivalence. For one adjacent transposition at labels \(j,j+1\), \(P_j=1\) is the only nonzero prefix and \(\mu=\delta_{j/n}\), proving sharpness and giving the actual ratio limit \(K(t)\) whenever \(j/n\to t\).

Across *all* nonidentity permutations the asymptotic lower limit of the ratios is at least \(1/4\). Indeed bounded \(q\) has the stronger lower limit just proved. For \(q\to\infty\), the uniform floor \(n\min U_{ii}\ge [n/(2(n-1))]\sqrt{1-16/n^2}\), the capacity rearrangement, \(H(S)\ge1\), and bounded \(\log H(S_0)\) give \(\liminf\ge1/4\). These facts do not evaluate the optimal constant amongst genuinely macroscopic permutations.
