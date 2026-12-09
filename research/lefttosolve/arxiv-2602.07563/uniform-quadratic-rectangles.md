# Full matching disk from a uniform quadratic dimension bound

For integers $m,n\ge k\ge2$, if $m\ge 10k^2$ or $n\ge10k^2$, Wästlund's matching transform has no zero in $|z|<mn/k$. This bound includes every value of the shorter dimension down to $k$. The previously established quadratic nonsaturated estimate carries the factor $n/(n-k)$; the separate saturated half-plane theorem still gives the better linear threshold when one dimension equals $k$. The argument uses the true queue recurrence and a binomial translation of its death-count coefficients. It proves a sufficient region, leaving boards with both dimensions below this threshold open in general.

Suppose $m\ge10k^2$, write $b=n-k$, $u=kz/(mn)$, and $a_j=nj/[k(b+j)]$. The [normalized queue recurrence](queue-cayley.md) for the exact contribution $Q_{j,d}$ of $d$ deaths, divided by the no-death contribution, is
\[
 D_{j,d} Q_{j,d}=x_jQ_{j-1,d}+(j-d+1)Q_{j,d-1}/m,\qquad
 x_j=1-a_j u,\quad D_{j,d}=(1-d/j)x_j+(d/j)(1-j/m).
\]
The no-death term is 1 in each row. All $x_j,D_{j,d}$ are nonzero in the disk from their positive real parts. It suffices to keep $\sum_{d\ge1}|Q_{k,d}|<1$. Put $q_{j,d}=Q_{j,d}/\binom jd$, $q_{j,0}=1$, with out-of-range entries in a preceding row chosen to be zero. Set $\theta=k/m$, $y=d/j$, $T=x_j/D_{j,d}$. The exact normalized recursion is
\[
 (1+d\gamma_j) q_{j,d}-d\eta_j q_{j,d-1}=(1-y)q_{j-1,d},
 \qquad \gamma_j=(a_j u/j-1/m)/x_j,\quad\eta_j=1/(mx_j).
\tag{1}
\]
In particular $T=(1+d\gamma_j)^{-1}$.

For all $0\le d\le j$, the factor $D=(1-d/m)(1-\beta u)$ has $0\le\beta=a_j(1-y)/(1-d/m)\le a_j\le1$. On the unit disk,
\[
 |(1-au)/(1-\beta u)|\le(1+a)/(1+\beta)\le(1-y/2)^{-1}.
\]
The first inequality follows by maximizing the squared ratio on the circle at $-1$; the last uses $\beta\ge a(1-y)$ and $a/(1+a)\le1/2$. Therefore, with $g=1/2-\theta>0$,
\[
 |T|\le1/E,\qquad E=(1-d/m)(1-y/2)\ge 1-y+g y.
\tag{2}
\]

**Small parameters.** For $|u|\le2/3$ one has $|x_j|\ge1/3$. Increasing first $j$ and then $d$ in (1) gives $|q_{j,d}|\le B^d$ with $B=3\theta/g$. In fact the right hand side after division by $1+d\gamma_j$ has norm at most $|T|B^d[(1-y)+d/(m|x_j| B)]\le B^d$ by (2).

**Translation at larger parameters.** Suppose now $2/3\le|u|<1$. Each $\gamma_j\ne0$, and the stationary moment sequence for (1) has base
\[
 p_j=\eta_j/\gamma_j=(b+j)/(c-b-j),\qquad c=mnu/k .
\]
Define translated moments
\[
 t_{j,d}=\sum_{l=0}^d\binom dl(-p_j)^{d-l}q_{j,l}.
\]
If $s_l=\sum_{r=0}^l\binom lr(p_{j-1}-p_j)^{l-r}t_{j-1,r}$ denotes the old moments translated to the new center, the binomial transform of (1) is exactly
\[
 t_{j,d}=T[(1-y)s_d-y p_j s_{d-1}].
\tag{3}
\]
The left-hand operator $d\gamma_j q_d-d\eta_j q_{d-1}$ becomes $d\gamma_j t_d$ under translation; on the right translation of $l q_{j-1,l}$ is $d s_d+d p_j s_{d-1}$. Both identities follow from $l\binom dl=d\binom{d-1}{l-1}$, or direct binomial expansion. At $d=j$ the first coefficient in (3) vanishes, so no bound is required on $s_j$ of a row with only $j-1$ slots. Set $p_0=p_1$ in the empty first row.

Put $p_* =\max_j |p_j|$, $B_0=p_*/g$, and $B_j=B_0+\sum_{h=1}^j|p_h-p_{h-1}|$. If $|t_{j-1,l}|\le B_{j-1}^l$, then $|s_l|\le B_j^l$ for all needed indices by the binomial theorem. Equation (3) now gives $|t_{j,d}|\le B_j^d$, since $(1-y)+y |p_j|/B_j\le1-y+g y\le E$. This induction starts with $t_{0,0}=1$. Inverting the translation gives $|q_{j,d}|\le(B_j+p_*)^d$. The same conclusion holds on the imaginary approach to $u=1$, because it required no lower bound on $|x_j|$ in this parameter range.

Writing $r=|u|$, one has
\[
 p_*\le \frac{\theta}{r-\theta},\qquad
 \sum_{h=2}^k|p_h-p_{h-1}|\le\frac{r}{(r-\theta)^2}\frac{k}{n}\theta .
\]
Indeed the real parameter $s=b+j$ lies in $[0,n]$, and the derivative of $s/(c-s)$ has modulus at most $|c|/(|c|-n)^2$. The two displayed bounds decrease with $r>\theta$.

**Closing the disk.** If $k\ge3$, then $\theta\le1/30$, $g\ge7/15$. In the small-parameter case $B\le(45/7)\theta$; in the other case
\[
 B_k+p_*\le\left[(1+15/7)(30/19)+600/361\right]\theta <(20/3)\theta.
\]
Thus the sum of the nonzero death-count magnitudes at row $k$ is at most
\[
 (1+(20/3)\theta)^k-1 \le \exp(20k^2/(3m))-1\le e^{2/3}-1<1.
\]
For the final strict inequality use $\log 2>2/3$, for example by strict Jensen applied to $1/x$ on $[1,2]$. For $k=2$ we have $\theta\le1/20$, $g\ge9/20$. The two constants are bounded by $3(20/9)<7$ and $(1+20/9)(60/37)+2400/1369<7$; consequently $(1+7/20)^2-1<1$. Every reference no-death factor is nonzero. The other orientation follows by transposing the actual board. Rank one is the elementary single exponential.

As $k\to\infty$, the same estimates have limiting constant 6 in both parameter ranges. Hence for every $C>6/\log 2$, the threshold $m\ge Ck^2$ also suffices for all sufficiently large $k$, uniformly in the other dimension.
