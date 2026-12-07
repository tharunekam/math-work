# An untruncated reciprocal-defect law at a putative finite positive derivative

Let \(X_0=\prod_p(1-1/p)^{B_p}\) with independent \(\Pr(B_p=1)=1/p\). Suppose its distribution function has finite derivative \(d>0\) at a fixed rational \(x=a/b\in(0,1)\) in lowest terms. For squarefree \(m\), write \(R_m=\varphi(m)/m,\ e_m=b\varphi(m)-am,\ p_m=P^+(m)\), with \(P^+(1)=1\). Omit \(e_m=0\) and write \(T_m=1/|R_m-x|=bm/|e_m|\). Fix \(T_0>1\) and either sign \(\sigma\). Put \(\alpha=30/43\).

For every fixed \(t>\alpha\) the sharp arithmetic sum satisfies
\[
 \sum_{\substack{T_0<T_m\le X,\ p_m\le T_m^t\\ \sigma e_m>0}}
 \frac1{|e_m|}\ \sim\ \frac{x e^\gamma t d}{2b}(\log X)^2. \tag{1}
\]
Here \(\gamma\) is Euler's constant. Thus a change of the sign or the prime cutoff has a specific prescribed effect on the leading term. The claim is conditional on the ordinary derivative. It is a paper result.

**Prefix input.** For \(D_P=\prod_{p\le P}p^{B_p}\) put \(R(D_P)=\varphi(D_P)/D_P\) and \(V(P)=\prod_{p\le P}(1-1/p)\). For \(\alpha<t<1\), the previously proved [conditional prime-process and prefix estimates](conditional-poisson-marks.md) give
\[
 \Pr\{1\le \sigma H(R(D_{H^t})-x)\le 2\}\sim d/H .
\]
As in the signed-window proof, bounds from slightly contracted and enlarged intervals handle the two endpoints of the finite-prefix event.

For \(t\ge1\) there is an elementary extension. In additive coordinates \(Y=-\log X_0\), the omitted independent tail \(W\ge0\) after \(P=H^t\) has mean \(O(1/(P\log P))=o(h)\), \(h=1/H\), by partial summation over the primes. Set \(y=-\log x\) and let \(\nu_P\) be the law of the additive prefix. Differentiability at \(y\) bounds the full mass of any centred interval of small radius \(r\) by \(O(r)\). Since \(\Pr(W\le h)=1-o(1)\), it follows that \(\nu_P([y-r,y+r])\ll r\) uniformly for \(h\le r\le\delta\), for a sufficiently small fixed \(\delta\). For a bounded normalized window, the full hit coming from tails \(\epsilon h<W<\delta/2\) is bounded by \(O(h\Pr(W>\epsilon h)+\mathbb E W)=o(h)\), by independence and the preceding bound applied to radius \(O(h)+W\). The contribution of \(W\ge\delta/2\) is \(o(h)\) by Markov. Squeeze on \(W\le\epsilon h\) between expanded and contracted windows, and let \(\epsilon\downarrow0\). The prefix therefore has the same first-order signed window mass as the full law. Changing coordinates back gives the preceding display, including \(t=1\).

**Removing the clipping.** Integrate the normalized finite-prefix window over \(H_0\le H\le X\), with fixed \(H_0>1\):
\[
 B_t(X)=\int_{H_0}^X
  \frac{\Pr\{1\le \sigma H(R(D_{H^t})-x)\le2\}}{V(H^t)}\,dH
 \sim \tfrac12 e^\gamma t d(\log X)^2
\]
by Mertens' product theorem and the prefix input. Each prefix pattern \(m\) has probability \(V(H^t)/\varphi(m)\). Interchanging the positive sum and integral gives the exact contribution
\[
 \frac{|[T_m,2T_m]\cap[H_0,X]\cap[p_m^{1/t},\infty)|}{\varphi(m)}
\]
for the prescribed sign. Denote the sum on the left of (1), with \(T_m/\varphi(m)\) in place of \(1/|e_m|\), by \(A_t(X)\). If \(p_m\le T_m^t\) and \(T_m\le X\), the entire interval \([T_m,2T_m]\) is counted in \(B_t(2X)\), apart from bounded initial terms. Conversely a summand contributing to \(B_{t-\delta'}(X)\) has \(T_m\le X\) and \(p_m\le(2T_m)^{t-\delta'}\le T_m^t\) once \(T_m\) is sufficiently large. For each constant upper bound on \(T_m\), the affected prime bounds also stay bounded, hence only finitely many exceptional patterns occur. Thus for \(0<\delta'<t-\alpha\),
\[
 B_{t-\delta'}(X)-O(1)\le A_t(X)\le B_t(2X)+O(1).
\]
Let \(\delta'\downarrow0\) after taking normalized limits. Finally \(1/|e_m|=(R_m/b)T_m/\varphi(m)\) and \(|R_m-x|=1/T_m\). The error in replacing \(R_m\) by \(x\) is \(O(1)\) uniformly in \(X\), by partial summation from \(A_t(X)=O((\log X)^2)\). This proves (1).

**Joint arithmetic consequence.** Put \(U_m=\log p_m/\log T_m\), \(V_m=\log T_m/\log X\) for \(T_m>T_0\). For \(\alpha<u_1<u_2<\infty\) and \(0\le v_1<v_2\le1\), the sum of \(1/|e_m|\) for either fixed sign, \(u_1<U_m\le u_2\) and \(v_1<V_m\le v_2\), divided by \((\log X)^2\), tends to
\[
 \frac{x e^\gamma d}{2b}(u_2-u_1)(v_2^2-v_1^2).
\]
This follows by four differences of (1) at cutoffs \(u_i\) and accuracy bounds \(X^{v_j}\), keeping the fixed lower cutoff \(T_0\). For \(v_1=0\) its lower contribution is zero. At \(x=3/4\) the coefficient in (1) is \(3e^\gamma td/32\) for each sign. Failure of the predicted growth, of signed equality at this scale, or of the displayed rectangular limit would exclude a finite positive derivative at that rational. No such failure has been proved here.

## A local asymptotic on every fixed accuracy annulus

The derivative hypothesis gives a stronger conclusion than differencing the quadratic leading term. Fix \(r>1\). For each fixed \(t>\alpha\),
\[
 \sum_{\substack{X<T_m\le rX,\ p_m\le T_m^t\\\sigma e_m>0}}\frac1{|e_m|}
 \sim \frac{x}{b}e^\gamma t d\,(\log r)\log X . \tag{2}
\]
For each fixed \(0<t\le\alpha\) the same sum is bounded above and below by strictly positive multiples of \(\log X\), with constants depending on \(r,t,x,d\) and the sign. Consequently every one of these fixed multiplicative accuracy intervals requires at least a positive multiple of \(\log X\) distinct squarefree patterns, since a nonzero integral defect has reciprocal at most one.

Here is a direct local argument. Replace the scaled hit window \([1,2]\) by \([1,1+\eta]\), where \(0<\eta<r-1\). Its contribution to the integral in \(H\) from one unrestricted \(m\) is now at most \(\eta T_m/\varphi(m)\). For the upper bound on the sum weighted by \(T_m/\varphi(m)\), every selected pattern with \(X<T_m\le rX\) contributes its entire length \(\eta T_m\) when \(H\) ranges over \([X,(1+\eta)rX]\) at exponent \(t\). For the lower bound, integrate only over \(((1+\eta)X,rX]\) at exponent \(t-\delta'\). Each contribution then has \(X<T_m\le rX\) and \(p_m\le T_m^t\) for all sufficiently large \(X\). Endpoints of the \(H\) integrals have no effect.

At exponent \(v>\alpha\) the integrand is \((1+o(1))\,e^\gamma v d\,\eta(\log H)/H\). The error tends uniformly to zero over each tail \(H\ge X\) for the fixed parameters. On dividing by \(\eta\log X\), the lower and upper constants are \(e^\gamma(t-\delta')d\log(r/(1+\eta))\) and \(e^\gamma td\log(r(1+\eta))\). Send \(\delta',\eta\downarrow0\). In this annulus \(R_m=x+O(1/X)\), so multiplying by \(R_m/b\) proves (2). For \(0<t\le\alpha\), the two-sided prefix mass bounds for every fixed exponent and signed test interval in [high-factorial-all-cutoff-tangents.md](high-factorial-all-cutoff-tangents.md) yield the stated upper and lower orders by the same proof with any fixed \(0<\delta'<t\) and \(0<\eta<r-1\).

At \(t<1/2\) these many hits must arise from distinct immediately preceding patterns. Write \(m=np\), \(p=P^+(m)\). Since \(T_m\ge p^{1/t}\), the Euler ratio \(R_n=R_m/(1-1/p)\) lies strictly above \(x\) for large hits, and \(p\) tends to infinity since a bounded prime cutoff yields finitely many patterns. If \(Q_n=b\varphi(n)/e_n\), the identity \(e_m=pe_n-b\varphi(n)\) gives
\[
 p\sim xT_n,\qquad |p-Q_n|=pT_n/T_m\ll_x p^{2-1/t}=o(1).
\]
These estimates are uniform for all qualifying patterns at large accuracy. Any one parent \(n\) has at most one sufficiently large integer \(p\) at distance less than \(1/2\) from its fixed \(Q_n\). Therefore (2)'s lower-order analogue below exponent \(1/2\) forces \(\gg_{x,t,r}\log X\) distinct parents in every such annulus, for each sign, whose nearest integer to \(Q_n\) is their largest child prime and gives the prescribed sign. Establishing a conflict with this local count is still open.
