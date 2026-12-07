# Equal four-sums at all ranks of an infinite B₃ set

Let $a_1<a_2<\cdots$ be distinct nonnegative integers with unique unordered three-sums (repetition allowed). At rank $n$, let $M_n$ be the largest number of disjoint four-element subsets of the first $n$ sites with one common sum. Write $s_n=n-4M_n$ for the least number of uncovered sites. Then

$$
                       \sum_{n\ge1}\frac{s_n}{n^2}=\infty .
$$

Thus no such infinite set has a four-sum matching missing only $O(n/(\log n)^{1+\epsilon})$ sites at every sufficiently large rank. For each fixed integer $k\ge0$, if $m_1<m_2<\cdots$ are infinitely many ranks admitting a matching missing at most $k$ sites, then

$$
           \sum_{j\ge2}\left(\frac{m_j-m_{j-1}}{m_j}\right)^2=\infty .
$$

In particular there are arbitrarily long consecutive stretches of ranks at which every matching misses more than $k$ sites. Neither assertion assumes a cubic upper bound. Both extend to every ordinary $B_h$, $h\ge2$, with $h+1$ in place of four. At a single finite cubic-scale endpoint a matching can miss just one site at each of two consecutive sums, by *ConsecutivePerfectOrbitFibers.md*.

## Finite separation from every fixed cubic comparator

For every real $D>0$ there is an explicit $c(D)>0$ such that for all sufficiently long finite ordinary $B_3$ rows
$$
       \frac1n\sum_{i=1}^n |a_i/n^3-D(i/n)^3|\ge c(D).
$$
This is a bound on each full prefix in the ordinary rank measure. Earlier stationary price and graph restrictions, in *UncappedRankPriceContinuity.md* and *SmoothCubicHostLogarithmicExclusion.md*, concern long moving logarithmic averages. The present argument uses only finite signed counts.

Set $M=\max(1,\lceil1536D\rceil)$, $b_j=2^{-j-3}$ for $0\le j<M$, and $e=D b_{M-1}^3$. Let $g(z)=(1-|z|/e)_+$. On the model $x(u)=Du^3$, restrict $u,v\in[b_j,2b_j]$ and let $w=(u^3+v^3)^{1/3}$. Take the third argument in
$$
                   [w,w+e/(96D b_j^2)].
$$
This lies in $[0,4b_j]\subset[0,1]$. The signed cubic value there has magnitude at most $3D(4b_j)^2e/(96D b_j^2)=e/2$. Distinct blocks overlap only on measure-zero boundaries. Their total contribution to the integral of $g(x(u)+x(v)-x(z))$ over three independent uniform ranks is at least $M e/(192D)\ge 8e$.

For the empirical sites $a_i/n^3$, a proper ordered triple $a+b-c$, meaning $c\not\in\{a,b\}$, has at most two presentations at each integer value. Indeed equality gives $a+b+c'=a'+b'+c$; ordinary $B_3$ identifies the negative site and the unordered positive pair. The improper tuples number at most $2n^2$. Hence the corresponding expectation of $g$ is at most $4e+2/n^3+2/n$. Coupling uniform (u\in(0,1]) with (i=\lceil nu\rceil), the expected error of one physical coordinate is at most (E+3D/n), where (E) is the left side of the finite separation estimate. The function (g) has Lipschitz constant (1/e), so
$$
             E\ \ge\ 4e^2/3-3D/n-(2e/3)(n^{-1}+n^{-3}).
$$
For example $c(D)=e^2$ works once $n\ge (9D+4e)/e^2$. The enormous scale in this elementary estimate is not optimized.

For $h\ge2$, the same separation holds with $a_i/n^h$ and $D(i/n)^h$. In a signed sum with $h-1$ positive slots and one negative slot, the negative site and the unordered positive multiset are unique whenever the negative site is absent from the positives. There are at most $(h-1)!$ permutations and $(h-1)n^{h-1}$ improper tuples. For the model choose all $h-1$ positive ranks in $[b,2b]$. Their combined $h$th root lies between $b$ and $2(h-1)^{1/h}b$. Choose the negative rank in a following interval of length $e/(C_h D b^{h-1})$. Here one can take $b_0=1/(4(h-1)^{1/h})$, $b=b_0 2^{-j}$, $C_h=2h(3(h-1)^{1/h})^{h-1}$, and $e=D(\min_j b)^h$. Its signed test is at least $1/2$, and a block contributes $e/(2C_hD)$. Taking $M> 8 C_hD(h-1)!$ blocks exceeds the empirical bound $2(h-1)! e+O_h(1/n)$ by a positive multiple of $e$. The same coordinate coupling gives a positive mean separation $c_h(D)$.

## A positive fraction of sites must be missed after a peak

Suppose $0<D=\limsup a_n/n^h<\infty$, and set $r=h+1$, $S_m=\sum_{i\le m}a_i$. Positivity of the limsup holds for every infinite $B_h$, since $\binom{n+h-1}h\le h a_n+1$. The normalized positive part of $a_i-Di^h$ has vanishing mean at scale $m^{h+1}$: split off finitely many early indices and apply the eventual bound $a_i\le(D+\varepsilon)i^h$ to the rest. Finite separation and the identity $v=2v_+-|v|$ now give
$$
                   \limsup_{m\to\infty} S_m/m^{h+1}
                   \le D/r-c_h(D).
$$
Choose fixed $delta,\gamma>0$ sufficiently small that $(D-r c_h(D)/2)(1+2\delta)^h<(1-\gamma)(D-\gamma D/2)$, reducing $c_h(D)$ if convenient. At every sufficiently large nearly maximal-price rank $n$ with $a_n\ge (1-\gamma/2)D n^h$, every integer $m\in[(1+\delta)n,(1+2\delta)n]$ satisfies
$$
                             r S_m/m\le(1-\gamma)a_n .
$$
Given any common sum $t$, if $t<a_n$, all sites at ranks $n,\ldots,m$ are too large to be used. If $t\ge a_n$, at most $r S_m/a_n\le(1-\gamma)m$ sites can be used. Thus **every** matching leaves at least $ho m$ sites uncovered throughout each such positive-width annulus, with any sufficiently small $ho\le\min(\gamma,\delta/(1+2\delta))$. At least $ho m/2-O(1)$ omissions have ranks at least $ho m/2$, and those sites have physical size at least $c_{h,\rho}m^h$ by the finite $h$-sum bound. In the first case a whole final block is omitted. A finite cap does not force the threshold $t$ of an arbitrary matching to be near the price peak.

## Uniform lower logarithmic frequency inside locally capped segments

The preceding peak statement admits a finite, translation-uniform version in the rank variable. Given fixed $h\ge2$ and $D>0$, there are $R>1$, $\delta,\rho>0$ and $N_0$ depending only on $h,D$ such that the following holds. Suppose a finite row extends through $RN$, $N\ge N_0$, and $P_i=a_i/i^h\le D$ for every $i\in[N,RN]$. This interval contains a full subinterval $[(1+\delta)n,(1+2\delta)n]$ of integer ranks on which **every** matching misses at least $\rho m$ sites at rank $m$. In particular on arbitrary long moving intervals obeying the same cap, the lower harmonic proportion of such ranks is bounded below by a positive constant depending only on $h,D$. No bound is imposed outside the interval.

For clarity, all constants in the cubic comparator argument may be made uniform for $d\in[c,D]$ with $c>0$: use the same number of dyadic blocks chosen for $D$ and use the smallest test radius $e=c(\min b)^h$ for all the models. The signed model bound still follows since its volume has denominator at most $D$, and the coupling error is uniformly at most $h^2 D/n$ in the coordinate estimate before division by $e$. By the universal $h$-sum capacity all large-rank prices have $P_i\ge c=1/(2h h!)$. Use a fixed resulting separation $\kappa>0$ for $d\in[c,D]$. If $D<c$ the local-cap hypothesis fails once $N$ is sufficiently large.

Choose $\eta>0$ and $0<\alpha<1/4$ so small that $2\eta+2D(2\alpha)^{h+1}<\kappa/4$. Starting at $n_0$ with $n_0\ge 3\alpha^{-(\lceil D/\eta\rceil+1)}N$, move from $n$ to any $i\in[\alpha n,n]$ with $P_i>P_n+\eta$ while possible. Each move adds more than $\eta$ to a number bounded above by $D$, so this stops within $\lceil D/\eta\rceil$ moves. The resulting $n$ still has $[\alpha n,n]$ in the capped segment and $P_i\le P_n+\eta$ throughout that interval. Its earlier sites are bounded by $a_{\lceil\alpha n\rceil}\le D(2\alpha n)^h$ by monotonicity. Therefore the positive part of $a_i-P_n i^h$, summed over all $i\le n$ and divided by $n^{h+1}$, is at most $\eta+D(2\alpha)^{h+1}$. The preceding absolute mean separation at $d=P_n$ yields $r S_n/n^{h+1}\le P_n-r\kappa/2$ for large $N$.

For $n\le m\le(1+2\delta)n$ the additional sites contribute at most $2\delta D(1+2\delta)^h n^{h+1}$ to $S_m$. Choose $\delta$ small enough that this is at most $\kappa n^{h+1}/4$ and choose the fixed $R$ large enough to include this extension of the initial $n_0$. It follows that $rS_m/m\le(P_n-r\kappa/4)n^h\le(1-\gamma)a_n$ with a fixed $\gamma>0$. The same two cases on the common total give the asserted annulus with fixed $\rho>0$. Applying this finite conclusion separately on consecutive disjoint rank intervals of ratio $R+1$ proves the lower harmonic proportion. On each complete interval the forced subinterval contributes at least a fixed positive harmonic mass, while the full interval contributes at most $\log(R+1)+o(1)$.

## Summing the rank deficits without assuming any upper cap

An appended site raises $M_n$ by at most one. This follows just by removing the one edge containing the new site from a matching. Hence $s_n$ is nonnegative and its successive increments are either $1$ or $1-r$. If $\sum s_n/n^2<\infty$, then $s_n/n\to0$: for any fixed positive height observed at arbitrarily large ranks, bounded slope provides disjoint rank intervals of length proportional to the sample rank, each forcing a fixed positive contribution to the series.

Now $M_n\to\infty$. Let $n_j=\min\{n:M_n=j\}$. An optimal matching at $n_j$ uses the new maximum, or it would occur earlier. Its total is at least $a_{n_j}$ and its $j$ disjoint edges have total mass at most $S_{n_j}$. Therefore for $m=n_j$
$$
                     a_m\le r S_m/(m-s_m).
$$
Write $u=n_{j-1}, L=m-u, \theta=L/m, \epsilon=s_m/m$. Between the records $s_{u+i}=s_u+i$ for $0\le i<L$, and $s_m=s_u+L-r$. It follows that
$$
   \sum_{i=u}^{m-1}\frac{s_i+1}{i^2}
       \ \ge\ \frac{L(s_u+1)+(L-1)L/2}{m^2}
       \ \ge\ \tfrac12\max\{\theta^2,\theta\epsilon\}.
$$
Discard the finitely many initial indices $u=0$. Both $\sum\theta^2$ and $\sum\theta\epsilon$ converge. Monotonicity of the sites gives
$$
          S_m-S_u\le L a_m\le\frac{r\theta}{1-\epsilon}S_m .
$$
As $\theta,\epsilon\to0$, the logarithm of the resulting upper multiplicative factor is bounded by
$$
      -r\log(1-\theta)+O_r(\theta^2+\theta\epsilon).
$$
The main term telescopes to $r\log(m/u)$. Thus $S_{n_j}=O(n_j^r)$, whence $a_{n_j}=O(n_j^{r-1})$. The relative record gaps tend to zero, so the same bound holds at every rank. We have obtained a finite positive price limsup. The preceding annulus result now shows that $s_m/m\ge\rho>0$ on infinitely many disjoint fixed-width multiplicative intervals. Their contributions to the supposed finite series are bounded below away from zero, a contradiction.

## Fixed tolerated deficits at a selected sequence of ranks

Suppose the squared relative gaps of a selected sequence $m_j$ of $k$-miss ranks were summable. Keep the first rank, and thereafter the first rank exceeding the last kept rank by more than $k$. Each retained jump merges at most $k+1$ original jumps, and Cauchy's inequality preserves square summability (the denominator of the merged gap is the larger endpoint). For each surviving rank $m$, let $ell$ be the largest site rank used in some such matching. Then $m-k\le\ell\le m$, these $ell$'s increase strictly, their squared relative jumps remain summable since $\sum_m k^2/m^2<\infty$, and the original matching fits in the $ell$-prefix. Its size is at least $(ell-k)/r$, so $a_\ell\le r S_\ell/(\ell-k)$.

Use the preceding product argument along these $ell$'s with $\epsilon=k/\ell$. The extra series $\sum\theta\epsilon$ converges since $(\ell-u)/\ell^2\le 1/u-1/\ell$. We again obtain a uniform $h$th-power cap. A sequence with relative gaps tending to zero intersects every sufficiently late rank annulus of the fixed positive relative width in the previous section, where a bounded number of omissions is impossible. This proves the second assertion.

The average fibre lower bound in a prefix of diameter $D n^3$ comes from distributing $\binom n4$ distinct quartets among at most $4Dn^3+1$ totals. On a $B_3$ row different quartets at a fixed total are disjoint, because any common site would give equal remaining triples. Thus this count guarantees coverage of order $1/(24D)$ of the row. It does not guarantee coverage approaching one and so does not contradict the annulus bound. The unrestricted Erdős 41 zero-liminf assertion remains open in this argument.
