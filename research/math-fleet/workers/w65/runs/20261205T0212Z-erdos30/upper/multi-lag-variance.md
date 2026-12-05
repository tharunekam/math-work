# A multiscale diameter and positional variance inequality

Let $a_0<\cdots<a_{K-1}$ be a Sidon sequence of integers, $K\ge2$, with actual diameter $N=a_{K-1}-a_0$. Set $\lambda=N/(K-1)$ and choose $u$ minimizing $\sum_i(a_i-\lambda i-u)^2$. Write $x_i=a_i-\lambda i-u$ and $V^2=K^{-1}\sum_i x_i^2$. Thus $V$ measures the positional RMS deviation at the actual chord slope, with a free vertical intercept.

**Theorem.** Fix any $1\le h<K$, and let $m=(h+1)/2$, $s=h(K-m)$. Then

$$
s(s^2-1)\ \le\
\lambda^2\left(K+\frac{3h-1}{2}\right)h(h^2-1)+48hKV^2. \tag{1}
$$

**Proof.** All $s$ positive differences $D_{i,d}=a_{i+d}-a_i$ with $1\le d\le h$ are distinct integers. Their sum of squared deviations from any common center, in particular $\lambda m$, is at least $s(s^2-1)/12$. Write $H=\sum_{d=1}^h(d-m)^2=h(h^2-1)/12$. The sum of the pure affine squares is

$$
\lambda^2\sum_{d=1}^h(K-d)(d-m)^2=\lambda^2(K-m)H
$$

because the centered ranks have zero third moment. The pure residual sum is at most $4h\sum_i x_i^2$ by $(x_{i+d}-x_i)^2\le2x_{i+d}^2+2x_i^2$.

For the cross term let $g_j=a_j-a_{j-1}\ge0$ for $1\le j<K$. The number of order-$d$ intervals containing gap $j$ is

$$
w_{j,d}=d-(d-j)_+-(d-(K-j))_+,
$$

by counting possible starting indices and removing the two truncated ends. For fixed $j$, $d-w_{j,d}$ is an increasing function of $d$. Its covariance with $d$ is nonnegative. Hence

$$
\sum_{d=1}^h (d-m)w_{j,d}\le\sum_{d=1}^h(d-m)d=H .
$$

Summing with weights $g_j$ yields $\sum_{d,i}(d-m)D_{i,d}\le NH$. Replacing $D_{i,d}$ by $x_{i+d}-x_i=D_{i,d}-\lambda d$ and using $N=\lambda(K-1)$, we obtain

$$
\sum_{d,i}(d-m)(x_{i+d}-x_i)
\le\lambda\sum_{d=1}^h (d-1)(d-m)d
=\lambda hH .
$$

The final identity follows by expanding $d=m+(d-m)$ and using the first and third centered moments. The cross term in the square expansion is twice $\lambda$ times this sum. Combining the three bounds proves (1).

Retaining the residual term yields a stronger local assertion. Define

$$
E_h=\frac1{Kh}\sum_{d=1}^h\sum_{i=0}^{K-d-1}(x_{i+d}-x_i)^2 .
$$

Then (1) holds with $12hKE_h$ in place of $48hKV^2$. In particular it controls increments on the indicated range of index separations even for marks far from the chord.

**Width consequence.** If $\lambda\le K$ and $\delta=K-\lambda$, then

$$
\frac{(K+\lambda)\delta}{K}
\le 3h+1+\frac{1+48V^2}{Kh^2}. \tag{2}
$$

Divide (1) by $h^3$. Use $(K-m)^3\ge K^3-3K^2m$, $(K-m)/h^2\le K/h^2$, $1-h^{-2}\le1$ and $\lambda^2\le K^2$ in the coefficient of $(3h-1)/2$. Since $3m+(3h-1)/2=3h+1$, rearrangement gives (2).

The same derivation gives (2) with $12E_h$ in place of $48V^2$. At $h$ nearest $4\delta/9$, $\delta\to\infty$, $\delta=o(K)$, this forces $E_h\ge(8/729-o(1))K\delta^3$.

In particular $\delta\ll1+(V^2/K)^{1/3}$. Choose $h$ comparable to $1+(V^2/K)^{1/3}$ when this fits in $[1,K-1]$, and otherwise use $\delta\le K$. Consequently, $V=O(K)$ throughout a family forces $K\le\sqrt N+O(N^{1/6})$: when $\lambda\le K$, (2) gives $\delta=O(K^{1/3})$ and $K^2-N=(\delta+1)K-\delta$; when $\lambda>K$, $N>K(K-1)$ already suffices.

For any family with $\delta\to\infty$ and $\delta=o(K)$, taking $h$ nearest $4\delta/9$ in (2) yields the more explicit requirement

$$
V\ge\left(\frac{\sqrt{2}}{27}-o(1)\right)\sqrt K\,\delta^{3/2}.
$$

In particular an actual family with quarter-power excess in cardinality must exhibit positional RMS of order at least $K^{5/4}$ if $\delta\asymp\sqrt K$. All these statements apply inside any consecutive subsequence, using its own chord and diameter. A uniform estimate $V=o(K^{5/4})$ would yield a little-$o$ improvement at exponent $1/4$. A fixed power saving $V=O(K^{5/4-\eta})$, $0<\eta<3/4$, would improve the cardinality error to $O(N^{1/4-\eta/3})$. The interval equidistribution estimates in [Javier Cilleruelo, *Gaps in dense Sidon sets*](https://matematicas.uam.es/~franciscojavier.cilleruelo/Papers/gap.pdf) alone do not supply these RMS bounds.
