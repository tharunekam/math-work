# A one-prime insertion identity for the actual far complementary windows

Use the fixed W28 complementary law: \(h=1/H,\ L=\log H,\ \ell=\log L,\ Y=L^{1/50},\ U=\exp\sqrt L,\ T=H^{\ell^{-1/4}},\ k=\lfloor2\ell/5\rfloor\). Force \(k\) distinct primes in \((Y,T]\), assigning reciprocal-product weights, before union with an independent ordinary \(1/p\) mask. Fix \(0<x<1\). For a squarefree observed prefix \(m\) through \(U\) write \(R_m=\varphi(m)/m\), \(n=\omega_{(Y,U]}(m)\), and \(K_n\) for its conditional late Euler-product law. We study \(R_m>x+2h\), with
\[
 \alpha=\log(R_m/(x+2h)),\quad \beta=\log(R_m/(x+h)),\quad
 \eta=\beta-\alpha\asymp_x h,\quad Q=(1-e^{-\beta})^{-1},\quad P=\max(U,Q).
\]
The fine window is \(I_H=(x+h,x+2h)\); it is equivalent to log loss in \((\alpha,\beta)\). For real \(P\ge U\) put
\[
 b_P(n)=\sum_{r=0}^k\binom n{k-r}M_r((P,T]),\quad b(n)=b_U(n),
\]
where \(M_r\) is the distinct size-\(r\) reciprocal-product sum over primes, including \(M_0=1\) for an empty band. Write \(V(y)=\prod_{p\le y}(1-1/p)\).

## Uniform upper, including the unresolved integer term

If \(\beta\ge2\eta\), then whenever \(P\ge T\), or whenever \(n\ge k\), one has
\[
 K_n(I_H/R_m)\ \ll\
 \frac{V(P)}{V(U)}\,\frac{b_P(n)}{b(n)}\ A\
 \frac1{\beta}\left(\frac{\eta}{\log(2+\eta P^2)}+\frac1{P^2}\right),     \tag{1}
\]
where \(A=1\) if \(P\ge T\) and \(A=(n+1)/(n+1-k)\) otherwise. Zero \(b_P(n)\) means zero probability. The implicit constant is absolute for \(H\) sufficiently large (depending on \(x\)). In the coarse window \(R_m\le x+2h+(D+12)L/(\ell U)\) at supporting minima and derivative candidates the rank proof in aca4bec3f420cfcfb842ea20386c8e8fabbafea3 gives \(n\ge ((1/2-1/50)/\log2)\ell-O_x(1)\), so \(A=O(1)\) throughout that window. The inner strip \(\beta<2\eta\) is already covered by the endpoint formulas of 0497d74fd0558ae086ce8a8373ad70834a759cb7.

Put \(a_p=-\log(1-1/p)\). Every selected mark in \((U,P]\) is forbidden if \(P>U\), since \(a_p\ge\beta\). Conditional on the observed prefix, the probability that this band is empty equals \(V(P)b_P(n)/(V(U)b(n))\). After this conditioning the ordinary independent bits above \(P\) have density tilt \(w(N)=\binom{n+N}k/b_P(n)\), where \(N\) counts ordinary marks in \((P,T]\): this follows by the exact hidden-label cancellation in aca4bec3f420cfcfb842ea20386c8e8fabbafea3. If \(P\ge T\) the tilt is identically one.

Let \(S=\sum_{p>P}a_p B_p\). For \(I=(\alpha,\beta)\), independence gives the exact insertion identity
\[
 \mathbb E[w(N)S{\bf1}_I(S)]
 =\mathbb E\sum_{\substack{p>P,\ B_p=0\\S+a_p\in I}}
    \frac{a_p}{p-1}\,w(N+{\bf1}_{p\le T}).                             \tag{2}
\]
Split according to the \(p\)-bit and multiply its absent probability by its odds \(1/(p-1)\); nonnegative summation is valid by Tonelli. In the nontrivial tilted case \(w(N+1)/w(N)=(n+N+1)/(n+N+1-k)\le A\). Also \(S>\beta/2\) on \(I\).

For every interval \(J\) of length \(\eta\) and \(P\ge U\) in this range, the deterministic sum of \(a_p/(p-1)\) over \(p>P\) with \(a_p\in J\) is
\[
                 \ll \eta/\log(2+\eta P^2)+ P^{-2}.                   \tag{3}
\]
If the lower endpoint of \(J\) is at most \(2\eta\), its positive portion has jumps at most \(3\eta\); use \(\sum_{p\gg1/\eta}p^{-2}\ll\eta/\log(1/\eta)\). Here \(P\ll_x1/\eta\) because \(\beta\ge2\eta\) and \(U=o(H)\), so this suffices. Otherwise write \(X\) for the lower end of the full prime interval under \(p=(1-e^{-a})^{-1}\). Any nonempty intersection has \(X\gg P\), real interval length \(y\asymp\eta X^2\), and \(y\ll X\), by differentiating and using the bounded ratio of the allowed jumps. Each weight is \(O(X^{-2})\). For \(y<2\) use the integer count; for \(y\ge2\) Brun--Titchmarsh's standard bound for primes in a real interval is \(O(y/\log(2y))\) (lengths comparable to \(X\) also follow from Chebyshev). This proves (3). Taking the supremum of (3) inside (2) and using \(\mathbb E w(N)=1\) proves (1).

In particular, for any fixed \(\varepsilon>0\), whenever \(Q\ge H^{1/2+\varepsilon}\) the right side of (1) is
\[
        \ll_{\varepsilon,x}\frac{\binom nk}{b(n)}
         \frac{V(Q)}{V(U)}\,\frac{\eta}{\beta\log Q}.                  \tag{4}
\]
For smaller \(Q\), (1) retains the contribution \(1/P^2\) of a single isolated prime, even if its allowable prime interval has subunit length.

## Asymptotic on a power range

Uniformly along \(\beta/\eta\to\infty,\ Q\ge H^{30/43+\varepsilon}\), the expression after \(\ll_{\varepsilon,x}\) in (4) is asymptotic to the true kernel (zero binomial means zero). Now \(P=Q>T\), so after the empty band conditioning all remaining marks are ordinary. The ordinary mean of \(S\) is \(O(1/(Q\log Q))\), hence \(S\le\beta/\sqrt{\log Q}\) with probability \(1-o(1)\). On this event the candidate primes in (2) have jumps in \((\alpha-S,\beta-S)\), all \((1+o(1))\beta\), and any corresponding prime is absent automatically since \(S=o(\beta)\). The whole open prime interval is above \(Q\); its endpoints are \((1+o(1))Q\), its length is \((1+o(1))\eta Q^2\), and each summand is \((1+o(1))/Q^2\).

Guth and Maynard, *New large value estimates for Dirichlet polynomials*, Annals of Mathematics 203 (2026), 623--675, Corollary 1.3, arXiv:2405.20552, gives the prime asymptotic uniformly for lengths \(X^{17/30+\delta}\le y\le X^{0.99}\). Here \(2-1/(30/43)=17/30\), so the fixed exponent margin in \(Q\) provides some fixed \(\delta>0\). For \(y>X^{0.99}\), partition into comparable pieces of length between \(X^{0.98}\) and \(X^{0.99}\), reducing \(\delta\) if needed; all endpoints are \((1+o(1))Q\). Open endpoint rounding costs \(O(1)\). The sum on the typical event in (2) is consequently \((1+o(1))\eta/\log Q\); (3) bounds the atypical contribution by \(o(\eta/\log Q)\). Since \(S=(1+o(1))\beta\) on \(I\), (2) gives the claimed asymptotic. The result estimates the conditional late measure at the actual displaced centres without differentiating a global CDF expansion.

## Exceptional gauge for the full square-root sector

For fixed \(1/2<\tau<1,\ a,b\ge0\) with \(a+b\sqrt\tau<\tau/2\), outside a set of zero Hausdorff gauge \(\psi_b(r)=r\exp[b\sqrt{\log(1/r)}\log\log(1/r)]\), the total forced fine contribution from all smooth prefixes \(R_m-x\le H^{-\tau}\), multiplied by \(H\), is \(\le\exp(-a\sqrt L\,\ell)\) for every sufficiently large \(H\). Prefixes \(R_m\le x+h\) contribute zero. Use the label domination measure \(\Xi_j\) in 295a1aada38b4be5894104290a948f02f9c2d80d on \(e^j\le H\le e^{j+1}\). For a mesh \(r=e^{-i}\), \(\tau j-O(1)\le i\le j+O(1)\), put \(t=i/j\), \(\lambda_j=\sqrt j\log j\). Labels \(m<\exp(i-\lambda_j)\) affect \(O(e^{i-\lambda_j})\) cells. Every other label satisfies \(\omega(m)\ge(t-o(1))\sqrt j\), uniformly. The same factorial-tilted ordinary Chernoff estimate as in that note gives their total \(\Xi_j\)-mass \(\le\exp[-(t/2-o(1))\lambda_j]\). Thus cells where mass of the enlarged mesh exceeds \(r\exp(-a'\lambda_j)\) for slightly larger \(a'>a\) have total \(\psi_b\)-cost \(O(\exp[-c\lambda_j])\), including the low labels, since \(a'+b\sqrt t<t/2\) uniformly for \(t\in[\tau,1]\). There are \(O(j)\) meshes and their costs are summable. On the complement, apply (4) on dyadic displacements \(d\gg h\) to bound the hit kernel by \(O_{\tau,x}(h/d)\) (use \(\eta/\beta\asymp_x h/d\), \(Q\gg_x H^\tau\)); use the trivial bound within \(O(h)\). Summing over \(O(L)\) bands costs less than the slack \(a'-a\). Compact exhaustion of \(0<x<1\) is allowed. This a.e. statement does not imply the exceptional set is avoided by every supporting minimum; the complete cofinal arithmetic upper remains open.

A sharper edge statement follows even on the granular side of the square-root boundary. Fix \(a,b,\zeta\ge0\) with \(a+2\zeta+b/\sqrt2<1/4\). Outside a fixed \(\psi_b\)-null exceptional set of centres, at all sufficiently large real \(H\) the normalized fine contribution from every prefix in
\[
        R_m-x\le H^{-1/2}\exp(\zeta\sqrt L\,\ell)
\]
taken together is at most \(\exp(-a\sqrt L\,\ell)\). Here and above the exceptional set of centres is fixed and the starting horizon may depend on the centre. Indeed the mesh proof works for \(t\ge1/2-o(1)\), taking its intermediate exponent strictly between \(a+2\zeta\) and \(1/4-b/\sqrt2\). For dyadic displacements \(d\gg h\), \(P=Q\asymp_x1/d>T\), and (1) gives \(K_n\ll_x(h/d)(1+Hd^2)\). Throughout the enlarged region the extra factor is \(O(\exp(2\zeta\sqrt L\,\ell))\), absorbed with room for the number of meshes. The innermost \(O(h)\) strip again uses the bound one.

For \(b>0\) the gauge \(g(r)=r\log(1/r)\) is little-oh of \(\psi_b(r)\). Consequently at Hausdorff-\(g\)-almost every genuine positive-slope supporting minimum, for each fixed \(0\le\zeta<1/8\), the conditional proportion of fine Palm hits in this entire enlarged region tends to zero at least as \(\exp(-a\sqrt L\,\ell)\) for some \(a>0\), at every sufficiently large horizon. Use the supporting-point lower \(H\Pi_H(R\in I_H)\ge L^{0.0756911-o(1)}\) in 58765911af660744398870851018cde63d817bab. The companion dense-divisor stopping theorem proves sigma-finiteness of this \(g\)-measure on the supporting set; positivity of its total \(g\)-measure is not asserted. Countably many rational parameters give the statement for all indicated \(\zeta\) by inclusion. This leaves both individual exceptional points and the more distant prefixes open.

The finite companion replay is check-stopped-prefix-and-far-window.cjs. Its exact integer outputs are pinned in stopped-prefix-and-far-window-receipt.json.
