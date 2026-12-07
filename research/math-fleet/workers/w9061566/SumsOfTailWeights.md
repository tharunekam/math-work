# Ordinary averages of high representation counts

For a set \(A\subseteq\mathbb N_0\), write \(R_A(n)=\#\{(a,b)\in A^2:a+b=n\}\). Let \(d\) be the upper ordinary density of its missing sums, and define
\[
q(r)=\begin{cases}(r-2)(r-4),&r\ge6,\\0,&0\le r\le5,\end{cases}
\qquad Q_A(N)=\sum_{n=0}^{N}q(R_A(n)).
\]
The following estimates hold for arbitrary \(A\).

1. If \(d\le7/32+10^{-7}\), then \(\displaystyle\liminf_{N\to\infty}Q_A(N)/N\ge10^{-9}\).
2. For every real \(K>0\),
   \[
   \liminf_{N\to\infty}Q_A(N)/N
   \ \ge\ \frac{(7/4-8d-8e^{-K/2})_+}{K}.
   \]
   One may take the supremum over \(K\). In particular a set whose missing sums have upper density zero, including every asymptotic basis of order two, satisfies \(\liminf Q_A(N)/N\ge9/40\).
3. If an integer \(M\ge6\) eventually bounds \(R_A\), divide either positive bound by \((M-2)(M-4)\) to get an ordinary lower-density bound for \(\{n:R_A(n)\ge6\}\). For an asymptotic basis with eventual cap six or seven, \(\{n:R_A(n)=6\}\) has lower ordinary density at least \(9/320\).

## A finite truncation that controls both tails

Fix \(K>0\). For each sufficiently large \(N\) put \(T=N/K\), \(u=1-1/T\), and \(B=A\cap[0,\lfloor N/2\rfloor]\). Write \(\mathbb E_v\) for expectation with weights \((1-v)v^n\), and \(p_0(B,v)\) for the probability of \(R_B(n)=0\). The two representation counts agree through \(\lfloor N/2\rfloor\). For every \(n\), \(R_B(n)\le R_A(n)\), and \(R_B\) vanishes above \(N\). The function \(q\) is nondecreasing on the nonnegative integers. Consequently
\[
 L_N:=\mathbb E_u q(R_B)\le KQ_A(N)/N,\qquad
 \mathbb E_{u^2}q(R_B)\le(1+u)L_N.
\tag{1}
\]
Partial summation gives \(p_0(A,v)\le d+o(1)\) as \(v\uparrow1\): if \(H(n)\) counts missing sums through \(n\), then \(p_0(A,v)=(1-v)^2\sum H(n)v^n\), and eventually \(H(n)\le(d+\eta)(n+1)\) for each \(\eta>0\). Thus for both \(v=u,u^2\),
\[
 p_0(B,v)\le p_0(A,v)+v^{\lfloor N/2\rfloor+1}\le d+e^{-K/2}+o(1).
\tag{2}
\]
The bounded interval makes the weighted high-count tail finite while introducing an explicitly controlled missing-sum error.

## The uniform Fourier estimate

All subsequent estimates apply along any sequence on which \(L_N\) is bounded. For \(v=u\) or \(u^2\), put \(S=(1-v)^{-1}\), \(r=\sqrt v\), \(F(z)=\sum_{a\in B}z^a\), \(\mu=\mathbb E_vR_B=F(v)^2/S\), and \(V=\operatorname{Var}_v(R_B)\). Since \(R_B\le5+q(R_B)\), (1) bounds \(\mu\) uniformly. An odd count occurs only on \(2B\), whose probability is \(F(v^2)/S\le F(v)/S=O(S^{-1/2})\). The quantity \(R_B^2-6R_B+8\mathbf1_{R_B>0}\) equals \(q(R_B)\) except at levels \(1,3,5\), where the absolute discrepancy is at most three. Expanding the variance gives
\[
 (\mu-5/2)^2+V-\mu=8p_0(B,v)-7/4+\mathbb E_vq(R_B)+o(1).
\tag{3}
\]

Define \(c_j=4^{-j}\binom{2j}{j}\) and
\[
 D_h(v)=\sum_{a,a+h\in B}v^a,\qquad
 b_h(v)=\mu\sum_{j\ge0}c_jc_{j+h}v^j.
\]
On the unit circle with Haar probability measure, set \(G(z)=|F(rz)|^2-\mu/|1-rz|\). The reverse triangle inequality and Parseval give \(\int G^2\le\int|F(rz)^2-\mu/(1-rz)|^2=SV\). The constant Fourier coefficient of \(G\) equals \(F(v)-\mu J(r)\), where \(J(r)=\int|1-rz|^{-1}=O(1+\log S)\); this estimate follows by integrating \(((1-r)^2+c\theta^2)^{-1/2}\) on \([-\pi,\pi]\), for \(r\) near one and an absolute \(c>0\). Since \(F(v)=\sqrt{S\mu}\), the square of this coefficient divided by \(S\) is \(\mu+o(1)\), uniformly for bounded \(\mu\). The binomial series gives the other Fourier coefficients, at \(\pm h\), as \(r^h(D_h(v)-b_h(v))\). Hence
\[
 \frac{2}{S}\sum_{h\ge1}v^h(D_h(v)-b_h(v))^2\le V-\mu+o(1).
\tag{4}
\]
Neither (3) nor (4) requires a single fixed set across the sequence of \(N\).

## The one-radius bound and its optimization

When \(\liminf Q_A(N)/N\) is finite, take a sequence attaining it. Then (1) bounds \(L_N\), and (3)–(4) at \(u\) give \(L_N\ge7/4-8p_0(B,u)-o(1)\). Equations (1)–(2) prove assertion 2. The case of infinite lower limit follows directly. For \(d<7/32\) the optimizing choice is \(K=2x\), where \(x>0\) uniquely solves \((1+x)e^{-x}=7/32-d\), as differentiation shows. For \(d=0\) the simple choice \(K=6\) gives a bound greater than \(9/40\), because \(e^3>20\). Indeed the Taylor sum through degree eight is \(806769/40320>20\).

## The two-radius bound at the density threshold

Suppose \(d\le7/32+10^{-7}\) and there are arbitrarily large \(N\) with \(Q_A(N)/N\le10^{-9}\). Take \(K=44\), so \(L_N\le44\cdot10^{-9}\), and write \(\delta=10^{-7}+e^{-22}\). Since \(e>2\) and \(e^3>20\), one has \(e^{22}>2\cdot20^7>2.5\cdot10^9\), hence \(e^{-22}<4\cdot10^{-10}\). At either radius, (1)–(4) imply \((\mu-5/2)^2\le8\delta+2L_N+o(1)<10^{-6}\) eventually. Both means therefore lie in \([2.499,2.501]\).

Write \(U_1=T^{-1}\sum u^h(D_h(u)-b_h(u))^2\) and \(U_2=T^{-1}\sum u^{2h}(D_h(u^2)-b_h(u^2))^2\), summing over \(h\ge1\). At the second radius \(S=T/(1+u)\). From (3)–(4),
\[
 U_1\le4\delta+L_N/2+o(1),\qquad
 U_2\le 2\delta+L_N/2+o(1).
\]
In particular
\[
 \limsup(U_1+10U_2)\le24(10^{-7}+4\cdot10^{-10})+\tfrac{11}{2}(44\cdot10^{-9})
 =2.6516\cdot10^{-6}.
\tag{5}
\]

For completeness, the competing lower bound follows from an elementary one-dimensional integral. Put
\[
 P(s)=\frac1\pi\int_0^\infty\frac{e^{-t}}{\sqrt{t(t+s)}}\,dt.
\]
For \(s=h/T\) in any compact subinterval of \((0,\infty)\), Stirling's estimate \(c_j\sim (\pi j)^{-1/2}\) and Riemann sums give \(b_h(u)=\mu_u P(s)+o(1)\) and \(b_h(u^2)=\mu_{u^2}P(2s)+o(1)\), uniformly there. To see uniformity, omit \(j/T<\eta\) and \(j/T>H\). The first omitted contribution is \(O(\sqrt\eta+T^{-1/2})\) using \(c_j=O((j+1)^{-1/2})\); the last is exponentially small in \(H\). The middle sums converge uniformly. The second-radius argument uses \(h/S=(1+u)s\).

Write \(b=b_h(u), c=b_h(u^2), x=D_h(u), y=D_h(u^2)\). All are nonnegative and \(y\le x^2\), by expanding a square of a sum of nonnegative terms. Then
\((c-b^2)_+\le |y-c|+2\sqrt c\,|x-b|\). If \(b\ge\sqrt c\) this is immediate. Otherwise, for \(x\ge\sqrt c\) use \(c-b^2\le2\sqrt c(x-b)\); for \(x<\sqrt c\) use \(y\le x^2\) and \((x^2-b^2)_+\le2\sqrt c\,|x-b|\). Weighted Cauchy–Schwarz yields
\[
 u^h(x-b)^2+10u^{2h}(y-c)^2
 \ge \frac{(c-b^2)_+^2}{4c\,u^{-h}+u^{-2h}/10}.
\tag{6}
\]

To bound (6), integrate over \(3.7\le s\le 8\). The gamma density \(e^{-t}/\sqrt{\pi t}\) has first two moments \(1/2,3/4\). Jensen's inequality and the global Taylor bound \((1+x)^{-1/2}\le1-x/2+3x^2/8\) for \(x\ge0\) give
\[
 P(s)\le\frac{1-1/(4s)+9/(32s^2)}{\sqrt{\pi s}},\qquad P(2s)\ge\frac1{\sqrt{\pi(2s+1/2)}}.
\]
Also \(P(s)\le1/\sqrt{\pi s}\). Thus \(c<0.6\) uniformly at large \(T\). On each tenth-wide bin use the left endpoint for the upper bound on \(b\), by monotonicity of \(P\), and the right endpoint for the lower bound on \(c\) and both denominator exponentials. The vanishing uniform errors and the flooring of bin endpoints in the shift sum do not affect the limiting lower bound. The following exact arithmetic evaluates the bounds after rounding each bin down. It uses the classical Archimedean inequalities \(223/71<\pi<22/7\). For \(e^{1/10}<1.105171\), sum the exponential series through degree five and bound the remaining terms by the degree-six term multiplied by \(70/69\).

```python
from fractions import Fraction as F
from math import isqrt

units = 0
for j in range(37, 80):
    left, right = F(j, 10), F(j+1, 10)
    correction = 1 - 1/(4*left) + 9/(32*left**2)
    b_upper_squared = F(2501,1000)**2 * correction**2 / (F(223,71)*left)
    c_lower_squared = F(2499,1000)**2 / (F(22,7)*(2*right+F(1,2)))
    c_lower = F(isqrt(int(10**12*c_lower_squared)), 10**6)
    exp_upper = F(1105171,10**6)**(j+1)
    denominator = F(12,5)*exp_upper + exp_upper**2/10
    units += int(10**9 * max(F(0), c_lower-b_upper_squared)**2 / denominator)
assert units == 26998
```

The factor \(10^9\) incorporates the bin width \(1/10\) when measuring mass in units of \(10^{-10}\). Hence \(\liminf(U_1+10U_2)\ge26998\cdot10^{-10}\), contradicting (5). This proves assertion 1. The estimate also holds with the earlier certified lower sum of \(26585\) units.

## Bounded counts

Under an eventual cap \(M\), finitely many exceptional targets contribute only \(O(1)\) to \(Q_A(N)\). Every other target with \(R_A(n)\ge6\) contributes at most \((M-2)(M-4)\). Dividing a lower bound for \(Q_A(N)/N\) by this maximum proves the first part of assertion 3. If the eventual cap is six or seven, only levels six and seven can contribute beyond the finite exceptions. Every level-seven target belongs to \(2A\). Indeed the non-diagonal pairs can be paired by swapping the summands. Moreover \(|A\cap[0,N]|^2\le M(2N+1)+O(1)\) by counting pairs by their sums, so \(2A\) has zero ordinary density. With \(q(6)=8\), \(q(7)=15\), the bound \(9/40\) gives the stated \(9/320\).

Li and Zhang's Theorem 1 gives the density threshold \(7/32\) for infinitely many counts above five. The estimates here concern the ordinary averages of the weighted excess, including for sets with unbounded counts. [An improvement of Konstantoulas' density constant](https://doi.org/10.4064/aa260528-23-7)
