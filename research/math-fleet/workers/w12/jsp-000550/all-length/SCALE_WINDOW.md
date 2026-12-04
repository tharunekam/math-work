# An elementary scale window for consecutive-product equations

Fix an interval length $k\ge2$. For odd $k$ put $x=n+(k+1)/2$,
$y=m+(k+1)/2$, with all integer offsets from $-h$ through $h$ and
$h=(k-1)/2$. For even $k$ put $x=2n+k+1,y=2m+k+1$, with odd offsets
from $-h$ through $h$ and $h=k-1$. Write $J$ for the set of positive
offsets. Let $F(x)$ be the product over all offsets of $x+j$. It is
the interval product times a scale independent of the start.

Suppose $aF(y)=bF(x)$, $y>x>h$, $a,b>0$. Write
$r=y/x=p/q$ in lowest terms, $x=dq,y=dp$, and
$\alpha=(b/a)^{1/k}$. Put $T=(\sum_{j\in J}j^2)/k$, equal to
$(k^2-1)/24$ for odd $k$ in our coordinates and $(k^2-1)/6$ for even $k$.
The reduced direction $p/q$ is the same with doubled or undoubled centers.

## Proof

The noncentral factors pair as $z^2-j^2$, so with $t=r^{-2}<1$,

$$
  (\alpha/r)^k=\prod_{j\in J}
  \frac{1-tj^2/x^2}{1-j^2/x^2}
  =\prod_{j\in J}(1+u_j),\qquad
  u_j=\frac{j^2(1-t)}{x^2-j^2}>0.
$$

In particular $\alpha>r$. Pad this product with ones until it has $k$
factors. The arithmetic-geometric mean inequality gives

$$
  \alpha-r\le r\sum_j u_j/k
    \le \frac{T(r-1/r)}{x^2-h^2}.
$$

For the reciprocal product, use $1-v_j=(1-j^2/x^2)/(1-tj^2/x^2)$, where
$v_j=j^2(1-t)/(x^2-tj^2)$. Pad with ones and apply the same inequality:

$$
  \alpha-r\ge \alpha\sum_j v_j/k>
     \frac{T(r-1/r)}{x^2}.
$$

All denominators are positive. Rearranging, every solution satisfies

$$
 V<x^2\le V+h^2,\qquad V=\frac{T(r-1/r)}{\alpha-r}.
$$

For $q>h$ the interval for $d^2$ has width $h^2/q^2<1$. The
enclosure using rational bounds for $\alpha$ can be wider. The algorithm
handles that case without discarding any integer candidates.

## Exact arithmetic and finite direction coverage

For every selected reduced ratio $1<b/a$, $ab\mid
\operatorname{lcm}(1,\ldots,k)/k$. A prime exponent in this last
integer is at most $\lfloor\log_2 k\rfloor<k$, so the algebraic root
is irrational. Integer powers certify $L/S<\alpha<(L+1)/S$ exactly.
The code asserts both strict inequalities for every ratio.

If $q<2h$, every reduced fraction $1<p/q<(L+1)/S$ is enumerated.
Otherwise $x=dq\ge2h$, and the upper bound above gives

$$
  \alpha-p/q\le
  \frac{4T(r-1/r)}{3d^2q^2}
   < C/q^2,\qquad
 C=\left\lceil\frac{4T}{3}\left(H-\frac1H\right)\right\rceil,\quad H=(L+1)/S.
$$

To enumerate every such fraction, partition $q\ge2h$ into consecutive
blocks $Q\le q\le E\le2Q-1$, truncated at the requested denominator
limit. Select a convergent $p_0/q_0$ of the rational $L/S$ with largest
denominator at most $Q$. The only property needed for correctness is its
coprimality. Good approximation reduces enumeration cost. Set
$\theta=Lq_0-Sp_0$, $t=q_0p-p_0q$. Then

$$
  St-\theta q=q_0(Sp-Lq),\qquad
  -SC/Q<Sp-Lq<E.
$$

The second bound follows from $p/q<\alpha<H$ and
$p/q>\alpha-C/q^2>L/S-C/q^2$. Allowing equality and rounding outward
produces an integer interval for $t$, then for $q$ at each $t$.
The congruence $p_0q\equiv-t\pmod {q_0}$ determines $q$ modulo $q_0$.
Enumeration of every integer on this progression plus a rounded strip test
therefore includes every necessary fraction. The determinant step does not
depend on a particular classification of continued-fraction approximants.

For $r<L/S$, $V$ is bracketed by rational
$T(r-1/r)/(H-r) < V < T(r-1/r)/(L/S-r)$. Integer division and integer
square roots enclose all possible integer $d$ with $x=dq$ in the
resulting window. If more than 17 integral scales remain, or if
$L/S\le r<H$, the code uses exact monotone search after checking $r<\alpha$.
Indeed $F(dp)/F(dq)=r^k\prod_j(1+j^2(1-r^{-2})/(d^2q^2-j^2))$
strictly decreases to $r^k$ for $dq>h$. Integer doubling brackets
the unique crossing, then binary search tests the integer equality there.
For even $k$ both centers must be odd, so only odd $p,q,d$ can yield a
valid root. Positivity, disjointness, the original product equation and
the original two LCMs are explicitly checked on each final candidate.

The resulting finite exclusion concerns the listed coefficient ratios and
all primitive center directions with $q\le Q_{\max}$. When every
necessary coefficient ratio has been selected, this excludes the original
LCM collision throughout that entire denominator range. Sampled ratios
only give an exclusion conditional on the corresponding ratio. No upper
bound on the common integral scale is assumed.
