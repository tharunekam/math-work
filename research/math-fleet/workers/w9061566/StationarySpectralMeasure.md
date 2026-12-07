# Stationary spectra of bounded additive representation counts

Let \(A\subseteq\mathbb N_0\) be an asymptotic basis of order two whose ordered representation function \(R(n)=\#\{(a,b)\in A^2:a+b=n\}\) has a finite eventual cap. Extend \(R\) by zero at negative indices. Sample a target \(n\ge0\) with probability \((1-u)u^n\), and observe the two-sided sequence \((R(n+j))_{j\in\mathbb Z}\). Any weak limit \(P\) of these laws as \(u\uparrow1\) is stationary. Write \(m\) and \(V\) for the mean and variance of the coordinate at zero under \(P\), and \(\nu\) for its centered spectral measure. Normalize circle Haar measure \(\lambda\) to have mass one, so \(\nu(\mathbb T)=V\).

There exists a nonnegative \(b\in L^2(\lambda)\) such that
\[
\int b\,d\lambda=1,\qquad \nu\ge m b^2\,d\lambda,\qquad m\ge2.
\tag{1}
\]
In particular the absolutely continuous part of \(\nu\) has mass at least \(m\). Its density is positive on a set of Haar measure at least \(m/V\). If the eventual cap is at most seven, both the fraction of the spectral mass carried by the absolutely continuous part and the Haar measure of the set on which its density is positive are at least
\[
\frac{1}{8-4\sqrt3}=\frac{2+\sqrt3}{4}=0.9330127\ldots .
\tag{2}
\]
Consequently a bounded candidate representation sequence having a purely singular centered spectral measure at even one of these Abel limits cannot come from an asymptotic basis of order two. This applies to singular continuous spectra as well as pure point spectra. The statement concerns the observable given by the coordinate, with no assumption of ergodicity.

## Construction of the limit and its spectral measure

Increase the cap to a finite \(M_0\) covering all initial values. The sequence \(x=(R(j))_{j\in\mathbb Z}\) and its translates lie in the compact metrizable space \(\{0,\ldots,M_0\}^{\mathbb Z}\). Let \(S\) be the left shift and \(P_u=(1-u)\sum_{n\ge0}u^n\delta_{S^n x}\). These probability laws have weakly convergent subsequences and \(u S_*P_u=P_u-(1-u)\delta_x\). Every weak subsequential limit \(P\) is therefore invariant under \(S\). The bounded continuous coordinate functions give convergence of their first and second moments. The centered spectral measure of the coordinate is the unique positive circle measure whose Fourier coefficient at each integer \(h\) is \(\operatorname{Cov}_P(x_0,x_h)\). Positivity follows by taking the variance of any finite linear combination of translates. The construction below also establishes existence of this measure directly.

Put \(T=1/(1-u)\), \(r=\sqrt u\), \(F(z)=\sum_{a\in A}z^a\), \(\mu_u=\mathbb E_{P_u}x_0=F(u)^2/T\), and \(V_u=\operatorname{Var}_{P_u}x_0\). The finite cap gives \(F(u^2)^2\le M_0/(1-u^2)\). Off the diagonal targets \(2A\), every positive \(R(n)\) is even. Since these targets have probability \(F(u^2)/T=O(T^{-1/2})\) and coverage has only finitely many exceptions, \(\mu_u\ge2-o(1)\). In particular \(F(u)\gg\sqrt T\).

On the unit circle define
\[
B_u(z)=\frac{|F(rz)^2-\mu_u/(1-rz)|}{F(u)},\qquad
H_u(z)=\frac{|F(rz)|^2}{F(u)}.
\]
Parseval gives \(\int H_u\,d\lambda=1\) and \(\int B_u^2\,d\lambda=V_u/\mu_u\). The reverse triangle inequality gives \(\int|B_u-H_u|\,d\lambda=o(1)\), since \(\mu_u\) stays bounded and \(\int|1-rz|^{-1}\,d\lambda=O(1+\log T)\). The latter bound follows by integrating \(((1-r)^2+2r(1-\cos\theta))^{-1/2}\). Thus \(\int B_u\,d\lambda\to1\).

Fix a subsequence giving \(P\). For every fixed \(h\ge0\), the Fourier coefficient at \(h\) of the measure \(\mu_uB_u^2\,d\lambda\) is exactly
\[
u^{h/2}\mathbb E_{P_u}[(x_0-\mu_u)(x_h-\mu_u)].
\]
This follows by multiplying the two absolutely convergent series for the centered generating function and its conjugate. The coefficients at negative lags agree by symmetry. All coefficients converge to those of \(\nu\), and the masses converge to \(V\). Density of trigonometric polynomials in continuous circle functions therefore gives weak convergence to \(\nu\).

## An absolutely continuous lower bound

The \(L^2\) norms of \(B_u\) are bounded. Pass to a further subsequence on which \(B_u\) converges weakly in \(L^2(\lambda)\) to \(b\). Testing against the constant and nonnegative functions gives \(\int b\,d\lambda=1\) and \(b\ge0\) almost everywhere. For every nonnegative continuous test function \(\varphi\), multiplication by \(\sqrt\varphi\) preserves weak \(L^2\) convergence. Weak lower semicontinuity of the squared norm now gives
\[
\int\varphi\,d\nu
=\lim\mu_u\int\varphi B_u^2\,d\lambda
\ge m\int\varphi b^2\,d\lambda .
\]
This proves (1) for the originally chosen limit \(P\). The auxiliary \(b\) may depend on the further subsequence. If \(\nu=w\,d\lambda+\nu_{\rm s}\) is the Lebesgue decomposition, then \(w\ge m b^2\) almost everywhere. Cauchy–Schwarz gives \(\int b^2\ge1\) and \(1\le\lambda(\{b>0\})\int b^2\). As \(m\int b^2\le V\), the mass and support estimates follow.

Under cap seven, the limiting coordinate is supported on \(\{2,4,6\}\). On these three levels, \(R^2=8R-12-4\mathbf1_{R=4}\). Consequently \(V/m\le8-m-12/m\le8-4\sqrt3\), proving (2). The absolutely continuous component permits bounded profiles with a broad continuous spectrum; these estimates alone leave the unrestricted conjecture open.

## Window counts and nonnegative linear combinations

The function \(b\) in (1) has real nonnegative Fourier coefficients. At each fixed positive lag \(h\), this follows from \(\|B_u-H_u\|_1\to0\), weak \(L^2\) convergence of \(B_u\), and the formula
\[
\widehat H_u(h)=\frac{r^h}{F(u)}\sum_{a\in A,\ a+h\in A}u^a\ge0.
\]
The coefficient at zero is one and the negative coefficients are obtained by symmetry. For finitely supported real weights \(c_j\ge0\), set \(Q(z)=\sum_j c_j z^j\) and \(s=\sum_j c_j^2\). Then \(\int b|Q|^2\,d\lambda\ge s\): its diagonal terms sum to \(s\) and all other terms are nonnegative. If \(s>0\), weighted Cauchy–Schwarz and (1) give
\[
\operatorname{Var}_P\!\left(\sum_j c_j x_j\right)
=\int |Q|^2\,d\nu
\ge m\int b^2|Q|^2\,d\lambda
\ge m\frac{(\int b|Q|^2\,d\lambda)^2}{\int |Q|^2\,d\lambda}
\ge m s .
\tag{3}
\]
Parseval gives the denominator \(\int |Q|^2\,d\lambda=s\). The all-zero case holds directly. Every block of length \(L\) therefore has variance at least \(mL\). Equality in the Cauchy–Schwarz step for nonzero \(Q\) requires \(b\) to be constant almost everywhere with respect to \(|Q|^2\lambda\), hence equal to one \(\lambda\)-almost everywhere, since a nonzero trigonometric polynomial has finitely many zeros. Equality throughout (3) is equivalent to \(b=1\) almost everywhere and \(\nu-m\lambda\) being supported on the zeros of \(Q\). The last possibility allows a residual spectral atom at a zero of the window polynomial.

There is a finite-scale version for moving windows of the original sequence. For any integers \(L=L(T)\ge1\) satisfying \(L\log T=o(\sqrt T)\),
\[
\frac1L\operatorname{Var}_{n\sim (1-u)u^n}
   \left(\sum_{j=0}^{L-1}R(n+j)\right)\ge \mu_u-o(1).
\tag{4}
\]
To prove this let \(Q_u(z)=\sum_{j=0}^{L-1}r^jz^j\) and \(s_u=\int|Q_u|^2\,d\lambda=\sum_{j=0}^{L-1}u^j=L(1+O(L/T))\). The nonnegative Fourier coefficients of \(H_u\) give \(\int H_u|Q_u|^2\ge s_u\). Since \(\|Q_u\|_\infty\le L\) and \(\|B_u-H_u\|_1=O(\log T/\sqrt T)\), we have \(\int B_u|Q_u|^2\ge s_u-o(L)\). Weighted Cauchy–Schwarz gives \(\int B_u^2|Q_u|^2\ge L-o(L)\).

Write \(a_n=R(n)-\mu_u\) for \(n\ge0\). Multiplying the centered generating function by \(Q_u\) and applying Parseval shows that \(\mu_u\int B_u^2|Q_u|^2\) is \(\mathbb E_u Y_n^2\) for \(Y_n=\sum_{0\le j<L,\,j\le n}a_{n-j}\). Put \(Z_n=\sum_{j=0}^{L-1}a_{n+j}\). The terms with \(n\ge L-1\) contribute exactly \(u^{L-1}\mathbb E_u Z_n^2\) to \(\mathbb E_uY_n^2\); the earlier terms contribute \(O(L^3/T)=o(L)\) by the finite cap. Also \(\mathbb E_u a_{n+j}=-u^{-j}\sum_{i<j}(1-u)u^i a_i=O(j/T)\) uniformly for \(0\le j<L\). Thus \((\mathbb E_u Z_n)^2=O(L^4/T^2)=o(L)\). Combining these estimates proves (4).
