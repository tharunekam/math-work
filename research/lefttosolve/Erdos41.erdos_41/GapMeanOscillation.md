# A dyadic rank interval with logarithmically growing mean gap oscillation

Let $0=a_1<\cdots<a_k$ be an integer $B_3$ row with $a_i\le D i^3$, where $D$ is fixed. There are $c_D>0$ and $k_0(D)$ such that every $k\ge k_0(D)$ has a good dyadic rank $8k^{1/3}\le m\le k^{5/12}/4$ and a consecutive rank interval $J\subset[m/2,2m)$ for which
$$
 \frac1{|J|}\sum_{i\in J}\left|\frac{g_i}{m^2}-
           \frac1{|J|}\sum_{j\in J}\frac{g_j}{m^2}\right|
 \ \ge\ c_D\log\log k,\qquad g_i=a_{i+1}-a_i .
$$
One may require $J$ to be a dyadic descendant of one of the three equal intervals of length $m/2$ partitioning $[m/2,2m)$. The result detects average fluctuations in a rank interval. A single gap attaining the previously proved logarithmic maximum does not by itself yield this lower bound on a dyadic mean oscillation.

## Exponential tail estimate on a finite dyadic tree

For a finite interval of length a power of two, let $x_i$ be nonnegative numbers, and let $B$ bound the mean absolute deviation from the mean on every dyadic subinterval. On any node $I$, select the maximal proper dyadic subintervals $J$ with mean of $|x-x_I|$ greater than $2B$. These disjoint intervals cover at most half of $I$, by the bound on the mean on $I$. Their own means obey $|x_J-x_I|\le4B$, because the parent mean of $|x-x_I|$ is at most $2B$ and the child has half its parent's size. Outside the selected intervals, inspection at the singletons gives $|x_i-x_I|\le2B$.

Repeat within each selected interval, using its new mean. The $s$-th generation covers at most $2^{-s}|I|$ indices. Outside that generation the oscillation above $x_I$ is at most $4sB$ for $s\ge1$. Hence, for $B>0$,
$$
 \frac1{|I|}\#\{i:x_i>x_I+4sB\}\le 2^{-s}.
$$
For $B=0$ the values are constant. It follows by summing the geometric tail that the mean of $\exp(c_0(x_i-x_I)_+/(B+1))$ is bounded by an absolute constant, for example with $c_0=(\log2)/8$.

## Applying the signed cell bound with a variable exponent

Let $B$ now be the maximum of the above dyadic mean oscillations over the three intervals in every good rank block, taking $x_i=g_i/m^2$ separately for each block. The root means are at most $16D$ because all gaps in $[m/2,2m)$ have total length at most $a_{2m}\le8D m^3$. With $K=1+16D+B$ and $\alpha=c_0/K$, the length-$m/2$ estimates give a single absolute constant $C$ such that on every good block
$$
 \frac1m\sum_{m/2\le i<2m}e^{\alpha g_i/m^2}\le C .
$$
Thus the normalized length in gaps larger than $t m^2$ is at most $C_1K e^{-c_0t/(2K)}$, by the elementary bound $u e^{-\alpha u/2}\le 2/\alpha$.

Use the finite weighted crossing inequality (1) of [ExponentialGapMoments.md](ExponentialGapMoments.md) with $H=k$ and $m_j=m_0 2^j$, where $8H^{1/3}\le m_0<16H^{1/3}$. Put
$$
 t_j=C_D' K(1+\log(2K)+j)
$$
with $C_D'$ sufficiently large. The tail bound gives $S_{m_j}(t_j)\le m_j^2 H^{1/3}/A$ for every good block, where $A=128\max(1,D)^{1/3}$. If $K>\log\log k$ the desired conclusion holds after decreasing the fixed lower constant. Otherwise $t_jm_j^2\le H/4$ for all large $k$, since $j=O(\log k)$ and $m_j^2\le k^{5/6}/16$.

Every fixed $Q=1+\lceil\log_4(18\max(1,D))\rceil$ consecutive rank indices have a good one. There are at least $n\ge c_D'\log k$ disjoint such groups for large $k$. The finite inequality and comparison to an integral give constants depending only on $D$ such that
$$
 C_D'' K\ \ge\ \log\left(1+\frac{c_D''\log k}{1+\log(2K)}\right).
$$
When $K\le\log\log k$, the right side is at least $\tfrac12\log\log k$ for all sufficiently large $k$. Hence $K\gg_D\log\log k$. Removing the fixed $1+16D$ gives the result for $B$.

Since the global sum on the rank window is at most $8D m$, and the mean absolute deviation of a nonnegative variable is at most twice its mean, a witnessing $J$ has length $O_D(m/\log\log k)$. Its average gap is at least $c_D m^2\log\log k/2$. This provides a local gap-spacing consequence at fixed cubic price. The root remains open.
