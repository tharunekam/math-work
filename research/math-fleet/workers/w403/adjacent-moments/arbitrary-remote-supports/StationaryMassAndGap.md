# Stationary mass and a stronger uniform width bound

Use the moving and stationary counts in [MovingOrderBand.md](MovingOrderBand.md). For stationary supports \(D,E\) corresponding to the smaller and larger terminal orders, write \(t=|D|\) and \(F=\operatorname{oddpart}((Q-1)!/(K-1)!)\). Then
\[
  \binom{K+t-1}{t}\ge F\ge2^{1-A}(K/2)^g,\qquad
   t\ge(1-1/A)g-1+1/A,\qquad |E|\ge(t-5)/2 .
\]
Divide the top equation by the common constant. The larger side has quotient at least one. The smaller side's quotient is a positive weighted average of coefficient ratios; their maximum is on its full subset and is at most \((K)_t/t!\). The binomial counts multisets on \(K\) symbols and is at most \(K^t\). Each unstripped factorial factor is at least \(K\); the total dyadic valuation is \(g+A-s_2(Q-1)\le g+A-1\). Finally \(c\le2b+5\) or \(b\le2c-1\) gives the lower bound on the other set. For \(g\ge\epsilon K/\log K\) both stationary supports have size \(\gg_\epsilon K\). Otherwise a sequence with \(t=o(K)\) would have \(\log\binom{K+t-1}{t}\le t\log(e(K+t)/t)=o(K)\), contrary to the lower bound. These are uniform necessary conditions across all speeds.

Take \(q=\min(k,j),\ d=|k-j|>0\), and \(x=b+2\) for a larger exceptional terminal or \(x=c\) for a larger ordinary terminal. In either case the smaller adjusted stationary count is at most \(2x+1\). The \(q\) matched factors in the larger-to-smaller falling-factorial quotient are at least \((x+i)/(2x+1+i)\) for \(1\le i\le q\). The remaining \(d\) larger-side factors are at least \(y=x+q\). Since
\[
 \log\frac{2(x+i)}{2x+1+i}\ge\frac{i-1}{2(x+i)}\ge\frac{i-1}{2y},
\]
the quotient is at least \(2^{-q}y^d\exp(q(q-1)/(4y))\). Its upper bound from the normalized top equation is \(2^{d+1}K\), in both orientations. Minimizing \(y^d\exp(a/y)\) gives \((ea/d)^d\). Thus
\[
 d\log_2\frac{e\,q(q-1)}{8d}<q+A+1.
\]
Using \(e>2\) gives the exact integer necessary test \([q(q-1)]^d< 2^{q+1}K(4d)^d\). Since \(K-3\le q\le K-1\) and \(d<(K+A)/(A-1)\), we also get
\[
 d\log_2\frac{e(K-3)(K-4)(A-1)}{8(K+A)}<K+A .
\]
The logarithm is \(A+\log_2(A-1)+\log_2(e/8)+o(1)\). With \(g\le d+2\), the denominator in the earlier uniform gap estimate thus improves by \(\log_2 A-O(1)\). When \(d=0\), the smaller terminal is ordinary and \(g=2\).
