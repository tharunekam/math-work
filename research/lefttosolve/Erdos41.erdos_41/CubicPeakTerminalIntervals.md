# Terminal intervals of cubic violations

Index an increasing sequence of nonnegative integers by positive rank. Suppose $a_i>D i^3$ at one rank $i$. Given $c>0$, choose positive integers $p,q$ with $c((q+p)/q)^3\le D$ and set

$$n=i+\lfloor pi/q\rfloor.$$

Every rank $j$ from $i$ through $n$ satisfies $a_j>c j^3$. Moreover

$$(p+q)(n-i+1)\ge p n.$$

Indeed, $j\le (q+p)i/q$ and $a_j\ge a_i$. Writing $x=\lfloor pi/q\rfloor$, the last inequality follows from $pi<q(x+1)$. Both endpoints count.

For a genuine infinite integer $B_3$ row, the pinned 15/14 shell theorem finds a peak $15i^3<14a_i$ in every $(14t64^{8192},14t65^{8192}]$, $t\ge1$. With $p=1,q=43$, the scalar slack is the integer $15\cdot43^3-14\cdot44^3=29$. The prefix ending at $n=i+\lfloor i/43\rfloor$ has a contiguous terminal interval of unit-cubic failures occupying at least $1/44$ of its ranks. The same argument implies the cumulative one-in-forty-four theorem directly.

For each $N\ge A=14\cdot64^{8192}$, choose $t=\lfloor N/A\rfloor+1$, so $N<At\le2N$. The terminal interval starts after rank $N$ and ends by $2^{185}N$, since $2\cdot44\cdot65^{8192}\le2^{185}\cdot43\cdot64^{8192}$. Thus a prefix with the stated fraction occurs in every sufficiently late multiplicative rank window of this fixed width.

On the analytic side, the existing uniform RMS shell bound supplies a peak for every $D<C_*=(4/3)(\int_0^1(1-x^2+x^4)^{-1/2}\,dx)^2$. Consequently for any $0<c<C_*$ and any $\delta<1-(c/C_*)^{1/3}$, terminal contiguous density $\delta$ occurs on arbitrarily late prefixes. For every sufficiently large base $N$, one such prefix lies within a fixed multiplicative window depending on $c,\delta$. At $c=1$, the limiting threshold is about 0.13595039544. The threshold in this analytic corollary uses the separate paper proof of the RMS shell lower bound. The integer 1/44 conclusion uses the Lean-checked 15/14 shell.

A single peak at rank $i$ also controls several thresholds simultaneously. At a prefix $n=i+\lfloor pi/q\rfloor$, for every $c>0$, all ranks from $i$ to $\min(n,\lfloor i(D/c)^{1/3}\rfloor)$ violate $c\,j^3$ whenever that interval is nonempty.

The same interval gives a bounded continuous statistic of the prices. Put $y=\log(D/c)/3>0$, $r=1+y$, and $H(s)=\min(\log(D/c),\max(0,\log(s/c)))$ for $s>0$, taking $H(0)=0$. From any sequence of peaks $a_i>Di^3$, choose $n=\lfloor ri\rfloor$. The terms of $H(a_j/j^3)$ for $i\le j\le n$ are bounded below by $\log(D/c)-3\log(j/i)$. The right side stays positive because $r<\exp(y)$. A Riemann sum yields

$$\limsup_{n\to\infty}\frac1n\sum_{j=1}^n H(a_j/j^3)
\ \ge\ \frac1r\int_1^r(\log(D/c)-3\log s)\,ds
\ =\ 3\bigl(y-\log(1+y)\bigr).$$

This choice of $r$ maximizes the displayed one-peak bound. Differentiating its numerator divided by $r$ gives a derivative of the sign of $\log(D/c)-3(r-1)$. With $c=1$ and $D$ approaching $C_*$ from below, the lower bound approaches $0.0292149757$. The bounded truncation means arbitrarily large exceptional prices cannot supply it through vanishingly few individual ranks.

Both monotone-sequence bounds can be attained without imposing the triple-uniqueness condition. For $D>c>0$, take integers $I_k=2^{2^k}$ and set $a_j=j+\lceil D I_k^3\rceil$ on each interval $I_k\le j<I_{k+1}$, extending the finitely many earlier values increasingly. This integer row is strictly increasing and its price limsup equals $D$. On each bounded dilation of $I_k$, its prices converge uniformly to $D(j/I_k)^{-3}$, and the number of ranks in earlier positive-excess intervals is $O(I_{k-1})=o(I_k)$. For fixed sufficiently large $R$, all ranks from $RI_k$ to $I_{k+1}-1$ have price below $c$, for all large $k$. Hence the upper density of $c$-violations is exactly $1-(c/D)^{1/3}$. The clipped logarithmic statistic has upper prefix mean exactly $3(y-\log(1+y))$. This identifies the precise limitation of transferring a single price peak using monotonicity alone.
