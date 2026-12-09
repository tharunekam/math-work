# A sharp uniform exponential bound for the weighted empirical bridge

Let U₁,…,Uₖ be independent uniforms, Fₖ their empirical distribution function, and j(r)=r(1−r). The Anderson–Darling statistic
\[
             A_k^2=k\int_0^1 (F_k-r)^2/j\,dr
\]
satisfies \(\sup_{k\ge1}\mathbb E\exp(tA_k^2)<\infty\) for every real t<1. Its exponential moment is infinite at each rank for t≥1.

## An exact entropy identity

For a probability density p bounded above and bounded away from zero put \(F(r)=\int_0^r p\) and \(a=F(1-F)/j\). Then
\[
 \int p\log p-\int(F-r)^2/j=\int [p\log(p/a)-p+a]\ge0.             \tag{1}
\]
Indeed \(\int p\log[F(1-F)]=-2\) by the change of variables F, and Tonelli gives \(-\int p\log[r(1-r)]=\int[F/r+(1-F)/(1-r)]\). Now \(a+(F-r)^2/j=F/r+(1-F)/(1-r)-1\). Nonnegativity follows pointwise on the right of (1). For a general density of finite entropy approximate by its dyadic conditional averages further mixed with a vanishing fraction of uniform measure. These densities converge in L¹ with entropies bounded by that of p by Jensen. Fatou proves the inequality for the limit. Equality for bounded positive densities is equivalent to \(F/(1-F)=c r/(1-r)\), c>0.

In real \(\mathcal H=L^2([0,1],dr)\) set
\[
 h_u(r)=({\bf1}_{u\le r}-r)/\sqrt{j(r)},\qquad
 \|h_u\|^2=-1-\log[u(1-u)] .
\]
The norm follows by integrating on either side of u. For every real \(g\in\mathcal H\),
\[
                \mathbb E e^{\langle g,h_U\rangle}\le e^{\|g\|^2/4}. \tag{2}
\]
First take smooth g compactly supported in (0,1), so G(u)=⟨g,hᵤ⟩ is bounded. Apply (1) to \(p=e^G/\int e^G\). Then
\[
 \log\int e^G=\int pG-\int p\log p
 \le\langle g,(F-r)/\sqrt j\rangle-\|(F-r)/\sqrt j\|^2
 \le\|g\|^2/4 .
\]
For general g use L² approximation and Fatou, since each hᵤ for interior u belongs to L². This is the radial spherical Onofri bound: G has mean zero and \(G'=-g/\sqrt j\). The coefficient 1/4 is sharp to quadratic order at \(G=c(r-1/2)\) as c→0. The proof here is elementary. For the sphere normalization see Dolbeault, Esteban and Jankowiak, *The Moser–Trudinger–Onofri inequality*, arXiv:1403.5042.

## Integrating one sample at a time

Put \(S_m=\sum_{i=1}^m h_{U_i}\), so \(A_k^2=\|S_k\|^2/k\), and
\[
 M(s)=\mathbb E e^{s\|h_U\|^2}=e^{-s}\int_0^1[u(1-u)]^{-s}du
       <\infty\quad(s<1).
\]
Fix 0<t<1 and p>1 with pt<1; put p′=p/(p−1). For fixed S, Hölder and (2) give
\[
 \mathbb E\exp\{(b/k)\|S+h_U\|^2\}
 \le M(p'b/k)^{1/p'}\exp\{(b+p b^2/k)\|S\|^2/k\}.                 \tag{3}
\]
In fact use (2) at \(g=2pbS/k\) before taking its 1/p power. Start \(b_0=t\) and set \(b_{j+1}=b_j+p b_j^2/k\). Then \(1/b_{j+1}\ge1/b_j-p/k\), so \(b_j\le B=t/(1-pt)\) up to j=k. When \(k\ge2p'B\), each argument of M is at most 1/2. Convexity gives \(\log M(s)\le2s\log M(1/2)\) on that interval and \(M(1/2)=\pi/\sqrt e\). Successive conditional applications of (3) therefore bound the full expectation by \(M(1/2)^{2B}\). For the finitely many smaller ranks \(\|S_k\|^2/k\le\sum\|h_{U_i}\|^2\) gives \(M(t)^k\); t≤0 is immediate.

At t=1 use the disjoint events on which every sample belongs to (s/2,s], for dyadic s↓0. Their probabilities are (s/2)ᵏ. On each, \(A_k^2\ge k\int_s^1(1-r)/r\,dr=k[-\log s-1+s]\). Hence the contributions to the exponential moment are bounded below by a common positive constant. This proves divergence at all t≥1.

## Application of the weight

Write \(I(h)=\int h^2/j\). The matching survival discrepancies have the same I as Fₖ−r, since their sign differs and pointwise conventions at sample labels have measure zero. In a putative physical central bound using this I in place of squared supremum norm, \(C<1\) and \(m^2<4a(1-C)\) suffice: completing the square bounds \(-a w^2+m|w|\sqrt{I(h)}+C I(h)\) by \(-\gamma w^2+C'I(h)\) with γ>0,C′<1. The theorem supplies uniformly bounded, slightly higher empirical moments. The old sup-norm coefficient obeys \(C_{\rm old}\ge\frac12\int(\Re\beta)_+\ge\frac12\Re T\to\infty\) near the natural pole. The new estimate controls fluctuations in the relevant endpoint weight, but deterministic bounds for the age, mixed and scalar terms are still required.

The iid Hilbert central limit theorem applies because \(\mathbb E\|h_U\|^2=1\) and \(\mathbb E h_U=0\). The covariance identifies the limit as \(B(r)/\sqrt{j(r)}\), B a Brownian bridge. Thus \(\mathbb E e^{tI(B)}<\infty\) for 0≤t<1 by truncation. The polygonal interpolation Bₙ on a finite grid is the conditional expectation of B given its grid values, also in the weighted Hilbert space by integrability. Jensen therefore gives \(\mathbb E e^{tI(B_n)}\le\mathbb E e^{tI(B)}\), as needed for the finite-grid Gaussian argument when the physical bound is established.
