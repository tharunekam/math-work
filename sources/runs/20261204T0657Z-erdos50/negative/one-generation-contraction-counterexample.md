# A uniform contraction fails on actual prime-product parents

A possible route to exclude a positive derivative is to sum normalized cylinder weights down the tree of increasing selected primes. This calculation identifies a strict failure of one such contraction, at infinitely many nodes for a single fixed interior \(x\). It uses the actual multiplicative ratio update. It makes no claim that \(F'(x)\) exists for the example.

For an above-target parent put \(r=\varphi(m)/m,\ \Delta=r-x,\ A=r/\Delta\) and \(W=1/(m\Delta\log A)\) for \(A>1\). If \(p>A\) is a new prime factor, then
\[
A'=\frac{A(p-1)}{p-A},\qquad
m'(r'-x)=m\Delta(p-A),\qquad
\frac{W'}W=\frac{\log A}{(p-A)\log A'} .
\]
Here \(m'=mp\). Replacing \(m\Delta\) by the integer defect \(b\varphi(m)-am\) for a rational \(x=a/b\) multiplies every weight in the same tree by the same constant.

Fix \(c=3/2\), a sufficiently large initial prime \(p_1\), and successively take \(p_{j+1}\) to be the first prime greater than \(cp_j^2\). By the prime number theorem \(p_{j+1}/p_j^2\to c\). Let \(m_j=\prod_{i\le j}p_i\) and \(x=\prod_{i\ge1}(1-1/p_i)>0\). The finite attained ratios \(r_j=r(m_j)\) decrease strictly to \(x\). Positivity follows from the at-least-quadratic growth of the primes. The recurrence for \(R_j=m_j/p_{j+1}\) is \(R_{j+1}/R_j=p_{j+1}^2/p_{j+2}\to 1/c\); hence \(R_j=c^{-j+o(j)}\). Also \(\log\log m_j=j\log2+O(1)\): iterate \(\log p_{j+1}=2\log p_j+O(1)\), with positive limiting value for \(2^{-j}\log p_j\), and sum the logarithms of the factors. Writing \(r_j-x\sim x/p_{j+1}\) gives
\[
m_j(r_j-x)\to0,\qquad m_j\log m_j(r_j-x)=(2/c)^{j+o(j)}\to\infty.
\]
In particular \(x\) is irrational: for a rational \(a/b\) the nonzero quantities \(m_j(r_j-x)\) would lie in \(b^{-1}\mathbb Z\). The prefixes of this representation all pass the divergence test for finite differentiation. Nothing here bounds possible approximation by other squarefree denominators.

Set \(p=p_{j+1}\), \(q=p_{j+2}\). After the \(p\) step, the relative loss from the unselected tail is \(u\sim 1/q\); the primes after \(q\) contribute \(O(q^{-2})\). Therefore
\[
A_j=\frac{p}{1+(p-1)u}=p-\frac1c+o(1),\qquad
\frac{\log A_{j+1}}{\log A_j}\to2 .
\]
The true child prime \(p\) has normalized weight \(W_{j+1}/W_j\to c/2=3/4\).

Consider in addition the primes \(a\) with \(A^{3/5}\le a-A\le A\), using \(A=A_j\). They are fresh, since the largest parent prime is \(p_j\ll\sqrt A\). The short-interval PNT gives
\[
\pi(A+t)-\pi(A)=(1+o(1))t/\log A
\]
uniformly for \(A^{3/5}\le t\le A\), because \(3/5>17/30\). Write \(t=a-A\) and note \(\log A'=2\log A-\log t+O(1)\) uniformly over this range. Partial summation against the displayed prime count yields
\[
\sum_{A^{3/5}\le a-A\le A}\frac{W(ma)}{W(m)}
=\int_{3/5}^1\frac{dv}{2-v}+o(1)=\log(7/5)+o(1).
\]
For the partial summation error, the weight is \(O(1/t)\) and its derivative is \(O(1/t^2)\); the prime counting residual contributes at most \(o(1)(1+\int_{A^{3/5}}^A dt/t)/\log A=o(1)\). The boundary change from excluding an exact endpoint prime is \(o(1)\).

Thus the sum over these two disjoint sets of children has normalized weight at least \(3/4+\log(7/5)+o(1)>1.08\). Even restricting to the genuinely continuing children \(a<A+A^{99/100}\), for which \(A'/a\to\infty\), gives \(3/4+\log((7/5)/(101/100))>1\). This removes concerns about children with a next cutoff slightly larger than their effective target. The failure occurs because a single nearby prime has order-one weight; average prime density at larger distances does not offset it. It rules out a uniform one-generation contraction based only on this weight and the single-spine necessary condition. It does not rule out a contraction averaged over different parents, or one using additional arithmetic information.

[Guth and Maynard, the short-interval prime number theorem used above](https://annals.math.princeton.edu/2026/203-2/p06)
