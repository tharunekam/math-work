# A quadratic rectangular bound for nonsaturated matching

For $2\le k<n$ put $R=n/(n-k)$. The matching-cost MGF is nonzero throughout $|z|<mn/k$ if
$$
 m\ge24Rk^2 .
$$
The two vertex classes can be exchanged. In particular $m\ge48k^2$ suffices uniformly for $n\ge2k$. This removes the factor $H_{k-1}$ in the earlier harmonic estimate at the cost of a larger absolute coefficient. When $n-k$ is small, the factor $R$ can be large. The result concerns the indicated region of parameters and uses the previous queue identification from Wästlund's Theorem 8.

Fix $|u|<1$ with $u=kz/(mn)$, set $M=m-k$, and put
$$
 a_j=\frac{nj}{k(n-k+j)},\qquad x_j=1-a_j u,\qquad
 D_{j,d}=\left(1-\frac dj\right)x_j+\frac dj\left(1-\frac jm\right).
$$
The no-death-normalized recurrence from **queue-cayley.md**, multiplied by $x_j$, is
$$
 D_{j,d}Q_{j,d}=x_jQ_{j-1,d}+\frac{j-d+1}{m}Q_{j,d-1},\qquad 1\le d\le j.
$$
The boundaries are $Q_{j,0}=1$ and $Q_{j-1,j}=0$. All $x_j,D_{j,d}$ have positive real parts. The MGF is a nonzero reference factor times $\sum_{d=0}^k Q_{k,d}$. Throughout $m\ge48k$ because $k\ge2$ and $R>1$. In particular
$$
 \frac mM\le\frac{48}{47},\qquad \frac{k}{M}\le\frac1{47},\qquad
 \frac mM e^{k/M}\le\frac{24}{23}.
$$
The last inequality uses $e^t\le1/(1-t)$ for $0\le t<1$.

## Bounds for the path comparison

At stage $j$ after $e$ cumulative deaths the normalized holding scale is $b_{j,e}=a_j m(j-e)/[j(m-e)]$. For $0\le b\le a\le1$ the disk ratio satisfies $|(1-au)/(1-bu)|\le(1+a)/(1+b)\le e^{a-b}$, using the maximum on the circle at $u=-1$, with equal parameters handled by cancellation. Thus the first holding at a stage, paired with the no-death reference, has modulus ratio at most $e^{e/j}$. Here $e$ counts deaths strictly before that stage and $a_j-b_{j,e}\le e/j$. Each death at stage $j$ has jump probability at most $j/M$. Each ending jump at stage $j$ contributes the probability ratio $m/(m-D_j)$, where $D_j$ now denotes the number of deaths through the end of that stage. For any set of remaining stages in a path with $d$ total deaths, these ending ratios multiply to at most $e^{kd/M}$. These are the earlier path estimates, used below for both possible locations of $u$.

Write $\varepsilon=|1-u|>0$. For any scale $0\le b\le1$, the magnitude of a holding is at most $\max(2,4/(3\varepsilon))$: if $b\le1/2$ its magnitude is at most two, and if $b\ge1/2$ the disk ratio with $a=1$ gives $|1-u|/|1-bu|\le 2/(1+b)\le4/3$. After a death we have the additional bound
$$
 \frac1{|1-b_{j,e}u|}\le \frac{j(m-e)}{e(m-j)}
 \le\frac{m k}{M}\qquad(e\ge1).
$$

If $\varepsilon\ge1/(8R)$, every additional holding is at most $32R/3$. For a death at stage $r$ the paired first holdings at later stages cost at most $\exp(\sum_{j=r+1}^k 1/j)\le k/r$. Multiplication by its jump probability cancels $r$. At most $k^d$ ordered stage lists are needed after particle identities are summed into the jump rates. Consequently
$$
 |Q_{k,d}|\le\left[\frac{32R}{3}\frac{k^2e^{k/M}}{M}\right]^d
 \le \left[\frac{256}{23}\frac{Rk^2}{m}\right]^d .
$$

## Early stages close to the pole

Now $\varepsilon<1/(8R)$. Call a stage early if $1-a_j\ge2\varepsilon$. These stages form an initial interval because $a_j$ is nondecreasing. On them $\Re(x_j)/|x_j|\ge2/3$: the numerator is at least $1-a_j$ and the denominator is at most $1-a_j+\varepsilon$. Since $a_j\ge j/k$,
$$
 \Re\left[(a_j u-j/m)\frac{\overline{x_j}}{|x_j|}\right]
 \ge (a_j-j/m)\frac{\Re x_j}{|x_j|}-a_j\varepsilon
 \ge a_j\left[\frac23(1-k/m)-\varepsilon\right]\ge\frac{a_j}{2}.
$$
Indeed $(2/3)(47/48)-1/8=19/36>1/2$. As $D_{j,d}=x_j+(d/j)(a_j u-j/m)$, projecting onto the direction of $x_j$ gives
$$
 |D_{j,d}|-|x_j|\ge\frac{d a_j}{2j}\ge\frac d{2k}.
$$
It follows by increasing induction in $j$, then $d$, that at every early stage
$$
 |Q_{j,d}|\le C_d=\frac1{d!}\left(\frac{2k^2}{m}\right)^d .
$$
In fact the inhomogeneous term is at most $(k/m)C_{d-1}=[d/(2k)]C_d$, and the preceding-row contribution is at most $|x_j|C_d$. The bounds also hold in row zero if the early interval is empty.

## Late stages and summation

For a late stage $j$,
$$
 \frac{k-j}{Rk}\le1-a_j=\frac{(n-k)(k-j)}{k(n-k+j)}<2\varepsilon .
$$
Hence $j>3k/4$ and there are at most $2Rk\varepsilon+1$ late stages. Moreover $\sum_{j>3k/4} 1/j\le1/2$ for $k\ge2$. For example, its $\lceil k/4\rceil$ terms are each at most $1/(k-\lceil k/4\rceil+1)$, and $3\lceil k/4\rceil\le k+1$ for these integers. Every late post-death holding is at most $\min(4/(3\varepsilon),mk/M)$, since the first entry exceeds two. Consequently the sum over late stages of these upper bounds is at most
$$
 B=(2Rk\varepsilon)\frac4{3\varepsilon}+\frac{mk}{M}
 \le\left(\frac83+\frac{48}{47}\right)Rk .
$$
This estimate is uniform as $u$ tends to $1$ in any direction inside the disk.

Let $j_0$ be the last early stage (zero if there is none). Condition the grouped complex transform on its count $d_0$ there. The normalized continuation to count $d$ is a sum over the nondecreasing stages of its $d-d_0$ additional jumps. The future queue depends only on $d_0$, not on the past path or particle names, by its endpoint recurrence. Thus the whole earlier aggregate $Q_{j_0,d_0}$ can be used before taking absolute values. In each continuation, the product of its late paired first holdings is bounded by $\exp(d\sum_{\rm late}1/j)\le e^{d/2}$, including all earlier deaths already counted in $d_0$. This is a *single* charge for the complete late continuation. Its ending-jump ratios cost at most $e^{kd/M}$. The remaining weighted list sum is at most $(kB/M)^{d-d_0}$ by allowing all ordered lists, since every additional jump probability is at most $k/M$. Therefore
$$
 |Q_{k,d}|
 \le e^{(1/2+k/M)d}\sum_{d_0=0}^{d}
       \frac{(2k^2/m)^{d_0}}{d_0!}(kB/M)^{d-d_0}
 \le \left[e^{1/2+k/M}(2k^2/m+kB/M)\right]^d .
$$
The last inequality uses $1/d_0!\le\binom{d}{d_0}$. The coefficient in brackets is less than $12Rk^2/m$. Indeed $e^{1/2}<5/3$, $e^{k/M}\le47/46$ and $(m/M)e^{k/M}\le24/23$ give the coefficient multiplier at most
$$
 \frac53\left[\frac{47}{23}
     +\left(\frac83+\frac{48}{47}\right)\frac{24}{23}\right]<12.
$$
(The exponential bound follows, for example, from $e<11/4<25/9$.)

Both locations of $u$ now give $|Q_{k,d}|\le (12Rk^2/m)^d$ for $d\ge1$. Under the stated inclusive cutoff the finite geometric sum is strictly less than one, so the zero-death term $Q_{k,0}=1$ cannot be cancelled. This proves the asserted zero-free disk as an ordinary mathematical consequence of the queue recurrence.
