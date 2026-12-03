# A rectangular zero-free region for exponential bipartite matching

Let $C_{k,m,n}$ be the minimum total cost of a $k$-matching in $K_{m,n}$ with independent rate-one exponential edge costs, and $F(t)=E\exp(tC_{k,m,n})$. Interchange the vertex classes so that $m\ge n\ge k\ge1$. Write $R=mn/k$.

**Theorem.** Suppose $m>k$, and put
$$
 X=\exp\!\left(\frac{k}{m-k}\right)
       \frac{m k^2(k+1)}{2(m-k)^2}.
$$
If $X<\log2$, then $F(t)\ne0$ for every $|t|<R$. In particular the asserted disk holds if $k\ge2,\ m\ge 2k^3$, or if $k\ge5,\ m\ge k^3$. The exact disk for $k=1$ follows directly from $C_{1,m,n}\sim\mathrm{Exp}(mn)$.

## Matching cost as a finite queue reward

Set $h_i=n-k+i$. At stage $i=1,\ldots,k$, add one customer to those left from the preceding stage. Customers have independent rate-one exponential lifetimes. The stage ends at an independent exponential time of rate $m-i$. Obtain the reward by integrating the live population divided by $h_i$ up to that time. The MGF of the total reward equals $F$.

Here is a derivation from the published recursion, without assuming an unpublished identification of the queue. Work near $t=0$, write $s_i=t/h_i$, and let $B_{i,d}$ denote the expectation of the exponential of the total tilted reward through stage $i$, multiplied by the binomial coefficient of the final population choose $d$. The falling binomial observable $f_d(j)=\binom jd$ obeys $Lf_d=-d f_d$ for the death generator $Lf(j)=j(f(j-1)-f(j))$, and $j f_d=d f_d+(d+1)f_{d+1}$. The immigration at stage entry sends $f_d$ to $f_d+f_{d-1}$. Integrating the tilted Kolmogorov equation against the exponential horizon density gives
$$
 (m-i+d-ds_i)B_{i,d}
 =(m-i)(B_{i-1,d}+B_{i-1,d-1})+s_i(d+1)B_{i,d+1}.
$$
Use $B_{0,0}=1$ and zero for impossible indices. Divide by $(m-i)^{\overline d}$, the rising factorial, equal to 1 for $d=0$. The resulting recurrence for $G_{i,d}=B_{i,d}/(m-i)^{\overline d}$ is
$$
 (m-i+d-ds_i)G_{i,d}
 =(m-i+d)G_{i-1,d}+G_{i-1,d-1}
 +s_i(d+1)(m-i+d)G_{i,d+1}.
$$
This is the equation of Wästlund [1, §2.3, equation 9, Theorem 8] for $F^{(d)}_{i,m,h_i}$, with the same boundary data and unique triangular solution by increasing $i$ and then decreasing $d$. Thus $B_{k,0}=F$. The argument here only requires $m>k$.

## Comparison with the path with no service completions

Put $M=m-k$, $u=t/R$, $a_i=ni/(kh_i)\le1$. At stage $i$, when $d$ deaths have already occurred, the population is $j=i-d$. The total event rate is $m-d$, the horizon probability is $(m-i)/(m-d)$, and the death probability is $(i-d)/(m-d)$. The holding time is independent of the event choice. Its tilted expectation is $(1-b_{i,d}u)^{-1}$, where
$$
 b_{i,d}=a_i\frac{i-d}{i}\frac m{m-d},\qquad 0\le b_{i,d}\le a_i\le1.
$$
Consequently the finite path expansion is analytic in the open unit disk. The contribution with zero deaths is
$$
 H_0=\prod_{i=1}^k\frac{m-i}{m}\frac1{1-a_i u}.
$$
It has no zeros there.

For a path with $D\ge1$ deaths let $r_q$ be the stage of death $q$, with $r_1\le\dots\le r_D$. This list determines the path. In each stage pair its first holding factor with the holding factor of $H_0$. If $d$ deaths have occurred strictly before the stage, their ratio satisfies
$$
 \left|\frac{1-a_i u}{1-b_{i,d}u}\right|
 \le\frac{1+a_i}{1+b_{i,d}}\le e^{a_i-b_{i,d}}\le e^{d/i}.
$$
For the first inequality the maximum of the linear fractional function on the closed unit disk is at $-1$, as is seen by differentiating the squared modulus in $\operatorname{Re}u$ on the circle. The common singularity in the case $a_i=b_{i,d}=1$ cancels identically. The last bound uses $a_i-b_{i,d}=a_i d(m-i)/(i(m-d))\le d/i$. Each death at stage $r$ therefore multiplies the product of these estimates by at most $\exp(\sum_{i=r+1}^k1/i)\le k/r$.

The death jump at stage $r=r_q$ has probability $(r-q+1)/(m-q+1)\le r/M$. It contributes an additional holding factor after the jump. Since $q\le r$ and $a_r\le1$,
$$
 |1-b_{r,q}u|^{-1}\le (1-b_{r,q})^{-1}
 \le \frac{r(m-q)}{q(m-r)}\le\frac{rm}{qM}.
$$
This includes $q=r$, when the population is zero and that holding factor is 1. Finally, if $d_i$ is the cumulative number of deaths at the end of stage $i$, the ratio of the horizon jump probability to that on the reference path is
$$
 \frac m{m-d_i}\le\exp(d_i/M).
$$
There are $k$ such factors and $d_i\le D$. Multiplication and summation now give
$$
 \left|H_{r_1,\ldots,r_D}/H_0\right|
 \le \left(\frac{e^{k/M} k m}{M^2}\right)^D
       \frac{\prod_{q=1}^D r_q}{D!},\qquad
 \left|F/H_0-1\right|\le\sum_{D=1}^\infty\frac{X^D}{D!}=e^X-1.
$$
For the second inequality we enlarged the sum over feasible nondecreasing lists to all ordered lists on $\{1,\ldots,k\}$, with total weight $(k(k+1)/2)^D$. If $X<\log2$ the ratio $F/H_0$ lies inside the open disk of radius 1 centered at 1, as claimed.

## Numerical constants by rational inequalities

When $m>2k$, $e^{k/(m-k)}\le (m-k)/(m-2k)$ gives
$$
 X\le \frac{mk^2(k+1)}{2(m-k)(m-2k)}.
$$
For $m\ge 2k^3$, write the right side as $(k^2(k+1)/(2m))/[(1-k/m)(1-2k/m)]$. Bound $k^2(k+1)/(2m)\le(1+1/k)/4\le3/8$ and the two denominator factors below by $7/8,3/4$. This gives $X\le4/7$. For $m\ge k^3, k\ge5$, the corresponding bounds are $3/5,24/25,23/25$, yielding $X\le125/184$. Both are strictly less than $56/81<\log2$, the latter inequality following from the first two terms of $2\operatorname{arctanh}(1/3)$.

**Scope.** This proves Wästlund's Conjecture 11 in the stated rectangular region. The argument leaves the general parameter range open. It uses the published MGF recurrence, independently of any formalization in progress.

[1] J. Wästlund, *Moment generating functions in combinatorial optimization: Bipartite matching*, arXiv:2602.07563v1, 2026. https://arxiv.org/html/2602.07563v1

**Related public desk results.** In the December 3, 2026 public problem notes for arXiv:2602.07563, IbnouT's note 1118101 reports a universal size-five certificate and an effective exponential large-side threshold. Note 1118439 subsequently reports the asymptotically stronger sufficient cutoff $\max(m,n)\ge k+12k^{5/2}$ by an argument using binomial modes and a telescoping contraction. These are the author's reported public claims; the proof above uses neither certificate. No priority is claimed here. For some moderate $k$ the numerical cubic cutoff in this note is smaller.
