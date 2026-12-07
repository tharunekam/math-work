# A full-disk bound of order $k^2\log k$ for nonsaturated rectangles

Let $2\le k<n$ and $H_j=\sum_{h=1}^j1/h$. A sufficient condition for Wästlund's full zero-free disk in an $m$-by-$n$ rectangle is
$$
     m\ \ge\ 2k^2\!\left(2+\frac{n}{n-k}H_{k-1}\right).
$$
In particular for $n\ge2k$ it suffices that $m\ge4k^2(1+H_{k-1})$. One can exchange the vertex classes. The exponent improves on the previously reported $k+12k^{5/2}$ sufficient threshold and the $8k^{5/2}$ refinement when $n/k$ is bounded away from one and $k$ grows. The saturated case $n=k$ has a separate [linear-aspect half-plane theorem](saturated-polymers.md). This estimate alone gives no resolution for the square.

Write $M=m-k$, $u=kz/(mn)$, and $a_j=nj/[k(n-k+j)]$. Divide all trajectories by the no-death transform. Consider a path through stage $k$ with $d$ deaths at nondecreasing stages $r_1,\dots,r_d$. At stage $j$ with $e$ prior deaths a holding has normalized exponential scale
$$
 b_{j,e}=a_j\frac{m(j-e)}{j(m-e)}\le a_j\le1.
$$
As in the [full trajectory estimate](rectangular-cayley.md), pair the first holding of each stage with its no-death counterpart; all other holdings occur immediately after a death. For $|u|<1$,
$$
 \left|\frac{1-a_j u}{1-b_{j,e}u}\right|\le e^{a_j-b_{j,e}}\le e^{e/j}.
$$
Thus a death at $r$ incurs at most $\exp(\sum_{j=r+1}^k1/j)\le k/r$ for its later paired holdings. Its jump probability is at most $r/M$. Finally each stage's horizon-jump probability relative to the no-death horizon-jump probability is $m/(m-D_j)$, where $D_j$ is the number of deaths through stage $j$. The product over all stages is at most $\exp(\sum_j D_j/M)\le e^{kd/M}$. Together these factors cost at most $(k e^{k/M}/M)^d$.

Every remaining holding is associated to a death, so its updated count $e$ satisfies $e\ge1$. At a death stage $j<k$ its contribution is bounded by
$$
 |1-b_{j,e}u|^{-1}\le(1-a_j)^{-1}
   =\frac{k(n-k+j)}{(n-k)(k-j)}\le\frac{kn}{(n-k)(k-j)}=:U_j .
$$
At $j=k$ use the strict improvement from the death itself:
$$
 |1-b_{k,e}u|^{-1}\le\frac{k(m-e)}{e(m-k)}
 \le\frac{k(m-1)}{M}=:U_k .
$$
A list of death stages determines its trajectory after particle identities are aggregated into the death rates. The weighted sum of nondecreasing lists is bounded by the sum over all ordered lists. Consequently its normalized total $Q_{k,d}$ satisfies $|Q_{k,d}|\le h^d$, where
$$
 h=\frac{k e^{k/M}}M\sum_{j=1}^k U_j
  =\frac{k^2 e^{k/M}}M\left[\frac{n}{n-k}H_{k-1}+\frac{m-1}M\right].
$$
Put $L=nH_{k-1}/(n-k)$. The hypothesis implies $m>2k$. Since $e^{k/M}\le M/(M-k)$, we have
$$
 h\le\frac{k^2}{m-2k}\left[L+\frac{m-1}{M}\right]\le\frac12 .
$$
For the last inequality, $m-2k\ge2k^2(L+2-1/k)$ and $(m-1)/M=1+(k-1)/M\le2-1/k$ as $M\ge k$. The normalized no-death term is 1, and $\sum_{d=1}^k h^d<1$. Multiplying by the nonzero no-death transform proves the claim using Wästlund's queue identification.

An optional tightening replaces each $U_j$ by the minimum of its displayed count-free bound and $j(m-1)/(m-j)$, since $a_j\le1$ and $e\ge1$. The proof above does not need this refinement.
