# A logarithmic predecessor with an exceptional rough product

Write $R_m=\varphi(m)/m$ for squarefree $m$. Fix $x\in(0,1)$ and a bounded interval $I$. Let $H$ tend to infinity, $L=\log H$, and $0\le v<1/2$. For each $H$ let $\mathcal P_H$ be a prescribed set of primes with $\sum_{q\in\mathcal P_H}\log q\le (\kappa+o(1))L$. For any candidate $m$, write $m=s b$ with $s$ formed from the support in $\mathcal P_H$ and $b$ the product of the remaining primes. Count labels satisfying

$$
R_m\in x+I/H,\qquad b\le H^v,\qquad \log m\ge (1-o(1))L.
$$

The last lower bound must be uniform on the family. A finite upper density at $x$ supplies it. A rational $x$ supplies it for every strictly signed window separated from zero, without a density assumption.

**Bounded lists.** There are $O_{x,I,v,\kappa}(1)$ labels whenever $\kappa<2(1-v)^2$. This allows all primes up to $\kappa L$ in the prescribed set by the prime number theorem. It places no restriction on the number of primes in $b$.

If every prime of $b$ is also at least $H^a$ for some fixed $0<a\le v$, set $d=\max(a,1-2v)$. The same conclusion holds when

$$
\kappa<\frac{2(1-v)^2}{2(1-v)-d}.
$$

Unlike a direct bound for $R_s$ at its coarser accuracy, the first result needs no lower bound on the exceptional primes.

**Counting proof.** For two distinct hits the logarithmic weight of their symmetric difference is at least $L-O_{x,I}(1)$. Indeed, cancel their common Euler factors. The quotient of the two remaining ratios is a rational different from one, with a denominator at most the product of the primes in their symmetric difference. The largest prime in that difference precludes equality. Both hits stay in a fixed compact subset of $(0,1]$ and differ by $O_I(1/H)$. Removing their two exceptional parts costs at most $2vL$. Therefore the distance between their low supports is at least $(1-2v)L-O(1)$, and in particular two hits cannot have the same low support.

In the second assertion $b$ has at most $v/a$ prime factors, so $1-R_b=O_{a,v}(H^{-a})$ and $R_s=x+O(H^{-a})$ for each hit. Distinct low supports then also have distance at least $aL-O(1)$ by the same argument. The resulting lower bound is $dL-O(1)$. Take $d=1-2v$ for the first assertion.

Let $N$ be the list size, $t_q$ the fraction of labels using $q\in\mathcal P_H$, $S=L^{-1}\sum_{q\in\mathcal P_H}\log q$ and $w=L^{-1}\sum_q t_q\log q$. The normalized mean distance between two independent uniformly drawn labels is

$$
2L^{-1}\sum_qt_q(1-t_q)\log q\le 2w(1-w/S).
$$

Empty or single-label families are immediate. Otherwise $1-v-o(1)\le w\le S\le\kappa+o(1)$. The claimed threshold satisfies $\kappa<2(1-v)$, so the concave bound is decreasing on this possible $w$ interval for large $H$. Its upper limit is at most $2(1-v)[1-(1-v)/\kappa]<d$. Distinct labels contribute at least $d-o(1)$, so $(1-1/N)(d-o(1))$ is bounded by a constant strictly smaller than $d$. This bounds $N$.

**Strict gain at the boundary for the actual logarithmic prime cutoff.** If $\mathcal P_H$ consists of all primes through $Y=\kappa L$, the bound also holds at the stated critical $\kappa$ and throughout some interval immediately above it, for each fixed $v,a$ (or fixed $v$ without $a$). Use the shifted-prime sieve in W28's [shifted-prime Plotkin proof](https://github.com/tharunekam/math-work/blob/8c59ce22/research/math-fleet/workers/w28/runs/20261205T1649Z-derivative-gauge/shifted-prime-plotkin.md).

Here is the parameter dependence needed in that use. For any fixed $0<\delta<1$, two disjoint subsets of primes up to $Y$, each of size at least $\delta Y/\log Y$, have

$$
\log\gcd\left(\prod_{p\in A}(p-1),\prod_{p\in B}(p-1)\right)>c_\delta Y.
$$

In the cited Selberg argument keep $\beta=1/100$ and choose $0<\alpha<\beta$ with $(4/\beta)\sqrt{\alpha/\beta}<\delta/4$. Assign each sieve prime in $[Y^\alpha,Y^\beta]$ to the side with more divisible predecessors. If the common log divisor were at most $\alpha\delta Y/4$, deleting the opposite-side multiples would leave each side with at least $3\delta Y/(4\log Y)$ elements. One side avoids sieve primes of total reciprocal sum at least $\tfrac12\log(\beta/\alpha)+o(1)$. The cited upper bound then gives at most $(\delta/4+o(1))Y/\log Y$ such primes. Its Selberg weights depend only on the upper sieving endpoint and apply unchanged for each fixed $\alpha$. This proves the assertion with $c_\delta=\alpha\delta/4$.

Split the low labels into boundedly many bins by $\log s$, each of width at most $dL/8$. Two distinct labels in a bin have low symmetric difference of total weight at least $dL-O(1)$. Their two directional differences consequently have weight at least $dL/3$ each. If $\kappa$ lies in a fixed compact interval around the critical value, each side contains at least $\delta Y/\log Y$ primes for a fixed $\delta>0$. The common divisor of their shifted products divides both cross numerators after common support is canceled, including when exceptional primes are restored. In detail, for $m=gA_0$, $m'=gB_0$ with disjoint quotients, $|R_m-R_{m'}|=R_g|B_0\varphi(A_0)-A_0\varphi(B_0)|/(A_0B_0)$ and $R_g\ge R_m\ge x/2$. The same holds for the low labels. Thus the stronger of the fine and coarse distance bounds gains at least $c_\delta Y-O(1)$. Reapply the mean-distance bound in each bin. At the critical value its previous upper bound is exactly $d$, and continuity preserves a strict gap on an interval above it.

**Contribution to the successor excess.** Use W28's positive child scale $T_m=1/(R_m-x)$ and $U_m=(\log m/\log T_m+1/4)T_m/[m(\log T_m)^2]$. Apply the count on $H<T_m\le2H$ with $I=[1/2,1]$. Here $\log m\le(\kappa+v+o(1))L$. If $x$ has a finite positive derivative, $mL/H\to\infty$ uniformly over these hits. To verify this directly, prescribe the exact support through $H^B$, with fixed $B>2+\kappa+v$. This cylinder has mass $\gg1/(mL)$, and its independent Euler tail has expected loss $O(H^{-B})$. All but $o(1)$ of its mass lies within $H^{-3/2}$ of $R_m$. Differentiability gives the full rescaled measure a Lebesgue limit on bounded intervals, so the maximal mass of any such $o(1/H)$ interval inside $x+O(1/H)$ is $o(1/H)$ by a finite mesh. The weaker assertion $m\gg H/L$ already follows from bounded upper density, by using a window of width $O(1/H)$ instead.

Each of the boundedly many labels per dyad thus has $U_m=o(1/L)$. Their cumulative child potential through $X$ is $o(\log\log X)$. At a rational $x=A/D$, $m(R_m-x)\ge1/D$ on this positive shell, so their whole potential is finite by $U_m\ll_{x,v,\kappa}1/L^2$. Consequently these children can be removed from the short-successor excess lower bound, losing $o(S_U(X))$ at any finite positive derivative. Indeed removing a nonnegative group of summands reduces a positive part by at most their sum, and $S_U(X)\gg_x\log\log X$.

In the individual-successor case $m=np$, with all primes of $n$ at most $\kappa\log H$ and $p\le H^v$, the predecessor cubic mass obeys $Z(n)\ll_\kappa(\log\log H/\log H)^2$. For instance, with $v=1/4$ the bound applies up to $\kappa=9/8$ and slightly beyond. The argument also covers multiple exceptional primes when their joint product meets the budget. It leaves the mesoscopic predecessor primes above logarithmic size with larger joint product unresolved.
