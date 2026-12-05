# Critical pointwise energy in arbitrary moving windows

Assume a nonnegative integer $B_3$ sequence $A$ has cubic two-sided count bounds. Use $r_k=2^k$, $R_k=8^k$, and independent arbitrary windows $W_k=[b_k,b_k+R_k]$ as in MovingWindowSingularity.md. Give each vertex in $W_k$ mass $1/r_k$ and rescale $W_k$ to $[0,1]$ to form $\lambda_k$. Every subsequential law over diverging intervals of $k$ is supported on measures $\lambda$ with
$$U_\lambda(x)=\int|x-y|^{-2/3}\,d\lambda(y)<\infty\qquad\text{for }\lambda\text{-almost all }x.$$
Uniformly over all those laws, for $t\ge2$ one has
$$\mathbb E\lambda\{x:U_\lambda(x)>t\}\le C\log(2+t)/t.$$
Thus every positive moment of $U_\lambda$ of order strictly below one is integrable against the joint measure $d\lambda\,d\Pr$. The full energy $\int U_\lambda\,d\lambda$ may diverge, as it must for any origin-centered limit satisfying $\lambda([0,h])\gtrsim h^{1/3}$ down to zero. If finite, its integral over $[0,h]^2$ would tend to zero, whereas that integral is at least $h^{-2/3}\lambda([0,h])^2$.

## Assign each old vertex to at most $L$ target windows

For an integer $L\ge1$ discard from $A\cap W_k$ every vertex lying in any earlier $W_j$ with $0\le j\le k-L$. Denote the resulting normalized measure by $\sigma_{k,L}\le\lambda_k$. Ordinary cubic packing gives $|A\cap W_j|\le C 2^j$, uniformly in all centers. Hence the removed normalized mass is at most $C2^{-L}$. Each actual integer vertex is retained in at most $L$ of the windows: after its first appearance in window $j$, every appearance in $k\ge j+L$ is discarded. This remains true when all target windows have the same center or when there are arbitrarily many overlaps.

For every integer $H\ge1$ the total number of ordered distinct pairs from the entire sequence at physical distance at most $H$ is at most $CH^{2/3}$ by the old-vertex signed padding in AdaptiveRankSpanAndPairClock.md. For $1\le l\le M$ form the normalized quantity
$$T_{k,l}=2^{2l/3}(\sigma_{k,L}\otimes\lambda_k)\{(u,v):|u-v|<2^{-l}\}.$$
At fixed absolute exponent $h=3k-l\ge0$, the weight per actual ordered pair is $2^{-2h/3}$. Its first vertex belongs to at most $L$ retained windows, and $h,k$ determine $l$. Thus the aggregate charge of all distinct pairs in one such column is $O(L)$. For fixed $M$ all equal-vertex pairs contribute only $O_M(1/r_k)$ per $k$. The finitely many $k$ with $3k<M$ disappear in diverging interval means. The number of distinct $h$ over $N$ consecutive shell indices and $1\le l\le M$ is at most $3N+M+2$.

Pass to a joint subsequential law of all $\sigma_{k,L}$ and $\lambda_k$. Weak limits retain $\sigma_L\le\lambda$ and $\|\lambda-\sigma_L\|\le C2^{-L}$ for every $L$. Product convergence, the open-set inequality and then monotone convergence in $M$ give
$$\mathbb E\sum_{l\ge1}2^{2l/3}(\sigma_L\otimes\lambda)\{|u-v|<2^{-l}\}\le CL.$$
Geometric comparison with $|u-v|^{-2/3}$, with the bounded off-diagonal-distance contribution included, gives $\mathbb E\int U_\lambda\,d\sigma_L\le CL$. It follows that the expected $\lambda$-mass of potentials larger than $t$ is at most $C2^{-L}+CL/t$. Taking $L=\lceil\log_2(2+t)\rceil$ proves the asserted tail and almost-sure pointwise finiteness.

Consequently $\lambda(B(x,h))=o(h^{2/3})$ at $\lambda$-almost every $x$: the ratio is bounded by the integral of the integrable potential kernel over a shrinking neighborhood. In particular $\lambda$ gives zero mass to every set of sigma-finite $2/3$-dimensional Hausdorff measure. To verify the latter, restrict to subsets where the ball estimate is uniformly at most $\eta h^{2/3}$ for $h<1/j$, place the center of each covering ball in the covered set at the cost of doubling its radius, apply the Hausdorff cover bound and then let $\eta\downarrow0$. At almost every rank $s$ in the nonzero mass interval of the increasing quantile $Q$ of $\lambda$, the quantile therefore satisfies
$$\frac{|Q(s+h)-Q(s)|}{|h|^{3/2}}\longrightarrow\infty,\qquad
\frac{|Q(s+h)-Q(s)|}{|h|}\longrightarrow0.$$
For the first conclusion, the interval between the two quantiles carries at least $|h|$ of the measure, and the small-ball estimate holds at $Q(s)$. Alternatively, bound $|h|/|Q(s+h)-Q(s)|^{2/3}$ by the integral of $|Q(t)-Q(s)|^{-2/3}$ over the intervening rank interval. The second conclusion is the almost-everywhere zero derivative of the quantile of the singular moving measure established in MovingWindowSingularity.md. Neither assertion prescribes a fixed power law between these endpoints.

## Finite adaptive rank-span form

In each moving window order its true vertices. Say a vertex in that window is bad if it belongs to an interval of $q+1$ consecutive window vertices whose endpoint span is at most $\varepsilon(qr_k)^{3/2}$, for some integer $u\le q\le v$, where $1\le u\le v$. For every run of $N\ge1$ consecutive shells, the total of the number of bad vertices divided by $r_k$ in each shell, averaged over the run, is at most
$$C\left(2^{-L}+L\varepsilon^{2/3}\big(1+(1+\log(v/u))/N\big)\right)$$
for every integer $L\ge1$ and $0<\varepsilon\le1$. The chosen centers, witness lengths and positions of vertices inside their witnesses are arbitrary.

Take $r_-,r_+$ the least and greatest $r_k$ in the run and truncate the physical distance kernel below $\tau=\varepsilon(r_-u)^{3/2}$ and above $X=\varepsilon(r_+v)^{3/2}$. For a bad retained vertex, the other $q$ vertices of its witness each have positive distance $d\le\varepsilon(qr_k)^{3/2}$ and contribute $\max(d,\tau)^{-2/3}\ge\varepsilon^{-2/3}/(qr_k)$. Each directed pair is used at most $L$ times because its first vertex is retained. The global pair-count bound and a dyadic sum between $\tau$ and $X$ bound the entire weighted charge by $CL(1+\log(X/\tau))$, including $\tau<1$ using integer distances. Adding the discarded mass bound and dividing by $N$ proves the result. With $\log(v/u)=O(N)$ and $L=\lceil\log_2(2/\varepsilon)\rceil$, the estimate is $O(\varepsilon^{2/3}\log(2/\varepsilon))$. This supplements the origin-shell bound by permitting a different adversarial spatial center at every scale. The unrestricted root remains open.
