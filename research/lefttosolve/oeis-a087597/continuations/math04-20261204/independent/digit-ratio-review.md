# Sharp bound for a signed decimal difference word

Let $d_0,\ldots,d_{N+1}$ be decimal digits in order from least to most significant. Put $\delta_i=d_{i+1}-d_i$, and define
$$
E=\sum_{i=0}^N\delta_i10^i,\qquad B=\sum_{i=0}^N|\delta_i|10^i .
$$
Then $|E|\le B\le19|E|$. Both constants are attained. In particular, the inverse search can use this bound for each finite signed difference group, without hypotheses on the initial digit, terminal digit, or number of places. The shared intermediate digits in the definition of successive jumps are essential.

The first inequality is the triangle inequality. If all jumps vanish, both sides are zero. Otherwise let $n$ be the highest nonzero position. The lower contributions to $E$ have total absolute value at most $9\sum_{i<n}10^i=10^n-1$. Thus the sign of $E$ is that of $\delta_n$. Complementing every digit by $d_i\mapsto9-d_i$ changes $E$ to $-E$ and fixes $B$. We can take $\delta_n=h-b>0$, where $b=d_n$, $h=d_{n+1}$. When $n=0$, $B=|E|$.

For $n\ge1$, let $F_n(b)$ be the minimum of $19E_{\rm lo}-B_{\rm lo}$ over all paths with $n$ lower jumps at positions $0,\ldots,n-1$ and terminal digit $b$. Then
$$
F_n(b)=20(b-9)10^{n-1}.
$$
For $n=1$ the quantity to minimize over initial digit $a$ is $19(b-a)-|b-a|$, which decreases with $a$ and reaches its minimum at $a=9$. For the induction step the last lower jump gives
$$
F_{n+1}(b)=\min_{0\le a\le9}
\left(20(a-9)10^{n-1} + (19(b-a)-|b-a|)10^n\right).
$$
As a function of $a$, the expression is continuous and piecewise linear. In units of $10^{n-1}$ its slope is $20-180=-160$ for $a\le b$ and $20-200=-180$ for $a\ge b$. Its minimum is therefore at $a=9$, where it equals $20(b-9)10^n$. This proves the formula. A minimizing path has all digits before the terminal $b$ equal to nine.

Adding the positive top jump now gives
$$
19E-B\ \ge\ 20(b-9)10^{n-1}+18(h-b)10^n
  =20\cdot10^{n-1}\bigl(9(h-1)-8b\bigr)\ \ge\ 0.
$$
Indeed $0\le b\le h-1$. The bound is sharp: digits $(9,0,1)$ in least-to-most-significant order give jumps $(-9,1)$, hence $E=1$ and $B=19$. The lower bound is attained by any one nonzero jump.

The argument independently verifies the coordinator's proposed digit inequality. It is an ordinary finite-word calculation. It supplies no infinitude result or Lean checker receipt.
