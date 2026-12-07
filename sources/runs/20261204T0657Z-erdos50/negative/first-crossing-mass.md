# First-crossing mass and the left derivative

Let \(0<x<1\), \(r_m=\varphi(m)/m\), \(r_1=1\), and \(q=P^+(m)\) for squarefree \(m>1\). A first crossing has \(r_m<x\le r_{m/q}\). Write \(s_m=x-r_m\), \(L_h=\log(1/h)\), and
\[
 S_x(h)=\sum_{\substack{m\ \mathrm{squarefree},\ m>1\\
                    r_m<x\le r_{m/q},\ 0<s_m<h}}\frac{1}{\varphi(m)}.
\]
The sum has nonnegative terms and may initially take the value \(+\infty\). For every finite \(d\ge0\),
\[
 \boxed{\quad F'_-(x)=d
 \quad\Longleftrightarrow\quad
 \lim_{h\downarrow0}\frac{S_x(h)}{hL_h}=e^\gamma d.\quad}       \tag{1}
\]
Here \(F\) is the continuous distribution of the independent Euler product \(X=\prod_p(1-1/p)^{B_p}\), with independent bits of means \(1/p\). The proof uses only probabilities on the left of \(x\). The limit in (1) includes the case \(d=0\).

## Exact first-crossing probability

Write \(W(h)=\Pr(x-h<X<x)=F(x)-F(x-h)\), using continuity at the endpoints. On \(X<x\), finite prefixes decrease to \(X\), so exactly one selected prime strictly crosses \(x\) for the first time. Its selected prefix is the unique \(m\) described above on that path. A parent equal to \(x\) is included. The crossing cylinders are disjoint. With \(M(t)=\prod_{p\le t}(1-1/p)\), the exact cylinder probability, specifying all bits through \(q\), is
\[
 M(q)\prod_{p\mid m}\frac1{p-1}=\frac{M(q)}{\varphi(m)}.
\]
Also \(0<s_m\le x/q\), because \(r_m=r_{m/q}(1-1/q)\ge x(1-1/q)\).

Fix a crossing with \(s=s_m<h\), let \(r=r_m\), \(u=h-s>0\), and \(D=\max(q,r/u)\). Any marked prime \(q<\ell\le r/u\) would itself cause a loss of at least \(u\), excluding \(X>x-h\). Avoiding all these marks has probability \(M(D)/M(q)\), including a prime exactly at the fatal threshold. Conditional on their absence, the remaining loss is bounded by \(rU_D\), where \(U_D=\sum_{\ell>D}B_\ell/\ell\) is independent of the prefix and the absence event. Chebyshev's upper bound for the number of primes and dyadic summation give
\[
 \mathbb E U_D=\sum_{\ell>D,\ \ell\ {\rm prime}}\ell^{-2}\ll \frac1{D\log D}.
\]
Thus \(\Pr(rU_D\ge u)\ll1/\log D\), since \(r/D\le u\). For \(h<x/2\) we have \(D\ge(x-h)/h\), giving a bound \(O_x(1/L_h)\) simultaneously for every eligible \(q,s\), including gaps arbitrarily close to \(h\). Multiplying by the cylinder probability cancels \(M(q)\) exactly. Summing the disjoint cases yields
\[
 \left(1-\frac{C_x}{L_h}\right)
 \sum_{0<s_m<h}\frac{M(\max(q,r_m/(h-s_m)))}{\varphi(m)}
 \ \le W(h)\le\
 \sum_{0<s_m<h}\frac{M(\max(q,r_m/(h-s_m)))}{\varphi(m)} .       \tag{2}
\]
All sums below are over first crossings. Equality \(s_m=h\) contributes zero to the strict window.

## Remote crossing primes under either boundedness hypothesis

Assume first \(W(t)=O(t)\). For any crossing with \(Q<q\le2Q\), its overshoot satisfies \(s_m\le x/Q\). Independent of the specified prefix, \(\Pr(U_q<1/Q)\ge1/2\) for large \(Q\) by the displayed mean estimate. On this event \(X\in(x-(x+1)/Q,x)\) because \(r_m\le1\). The cylinders being disjoint, their total prior probability is at most \(2W((x+1)/Q)=O(1/Q)\). Since \(M(q)\gg1/\log Q\) throughout that shell, summing over dyadic shells gives
\[
 \sum_{q>Y}\frac{1}{\varphi(m)}
 \ll\sum_{j\ge0}\frac{\log(2^{j+1}Y)}{2^jY}
 \ll\frac{\log Y}{Y}.                                            \tag{3}
\]
Mertens' product theorem supplies \(M(t)\log t\to e^{-\gamma}\). [Diamond and Pintz, *Oscillation of Mertens’ product formula*](https://www.numdam.org/item/JTNB_2009__21_3_523_0/)

Alternatively, assume \(S_x(t)=O(t\log(1/t))\). Each crossing with \(q>Y\) has \(s_m\le x/q<x/Y\), so the same left side of (3) is at most \(S_x(x/Y)=O(\log Y/Y)\). Consequently either boundedness hypothesis suffices. In both cases choose \(Y=Y_h=L_h/h\). The total unweighted mass of crossings with \(q>Y_h\) is \(O(h)=o(hL_h)\).

## Squeezing the limits

Since \(D\ge(x-h)/h\), monotonicity and Mertens' theorem give an upper bound for (2) of \((e^{-\gamma}+o(1))S_x(h)/L_h\), without restricting \(q\). Fix \(0<\delta<1\) and retain from the lower bound only \(s_m<(1-\delta)h\), \(q\le Y_h\). Then \(r_m/(h-s_m)\le1/(\delta h)\), so
\[
 (x-h)/h\le D\le\max(L_h/h,1/(\delta h)),\qquad
 M(D)=(e^{-\gamma}+o(1))/L_h
\]
uniformly for the retained crossings. The omitted unweighted mass from the restriction on \(q\) is \(O(h)\) by (3). We have proved, under either boundedness hypothesis, the two inequalities
\[
 W(h)\le \frac{e^{-\gamma}+o(1)}{L_h}S_x(h),\qquad
 W(h)\ge \frac{e^{-\gamma}-o(1)}{L_h}
                   \big(S_x((1-\delta)h)-O(h)\big).             \tag{4}
\]
If \(W(h)/h\to d\), the first inequality gives \(\liminf S_x(h)/(hL_h)\ge e^\gamma d\). Apply the second at \(h/(1-\delta)\) to get \(\limsup S_x(h)/(hL_h)\le e^\gamma d/(1-\delta)\). Let \(\delta\downarrow0\). Conversely, if \(S_x(h)/(hL_h)\to c<\infty\), the two inequalities give \(\limsup W(h)/h\le e^{-\gamma}c\) and \(\liminf W(h)/h\ge(1-\delta)e^{-\gamma}c\). Again let \(\delta\downarrow0\). This proves (1).

Equation (1) reduces the left derivative to a positive arithmetic sum over squarefree first crossings. A finite positive two-sided derivative would also require a matching right derivative.

