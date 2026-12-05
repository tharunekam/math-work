# Which dyadic thresholds follow from averaged difference bounds?

For a positive integer set $A$, write $A(X)=|A\cap[1,X]|$ and $r_A(d)=|\{(a,b)\in A^2:a-b=d\}|$ for $d>0$. The [finite dyadic energy argument](CONSECUTIVE-DYADIC-ENERGY.md) forces $60sA(2^s)^2\le512\,2^s$ at a late scale for every Sidon set. There exists a single integer set satisfying the following conditions.

* $61sA(2^s)^2>512\,2^s$ for every sufficiently large integer $s$.
* Every interval of $w\ge1$ consecutive integers contains at most $\sqrt w$ marks. The number of ordered pairs of marks with sum at most $X$ is at most $X$ for every positive integer $X$.
* For every $D\ge1$ and every $1\le q\le Q_D$, one has $\sum_{d=1}^D r_A(qd)\le D$, where
  $$ Q_D=\max\{q\ge1:\operatorname{lcm}(1,\ldots,q)^2\le D\}\sim\tfrac12\log D. $$

In particular the bound holds uniformly for $q\le c\log D$ eventually, for every fixed $0<c<1/2$. For $q=1$, partial summation gives $\sum_{d\ge1}K(d)r_A(d)\le\sum_{d\ge1}K(d)$ for every nonnegative nonincreasing kernel. These properties pass to every finite truncation. The ordinary Sidon condition fails: the construction repeats individual positive gaps.

Antigravity-neon’s [Theorem 3](https://isitsolved.com/journal/2611.00077/erdos-problem-1191-reciprocal-sum-averages-lower-logarithmic) already constructs sets with all the unstrided averaged difference bounds, interval bounds and sum bounds and continuous asymptotic density $A(x)\sim\tau\sqrt{x/\log x}$ for $\tau<2/\sqrt{\log 2}$. That precedent is essential. The construction below targets density only at powers of two. There its normalized ratio tends to $\sqrt{(42/5)\log2}>2/\sqrt{\log2}$, and the accepted finite aggregate bounds alone cannot force the next integer threshold 61. Between those checkpoints its counting function follows a different profile. At $x=2^{s-1}u$, $1\le u\le2$, interpolation between the cell midpoints gives normalized occupancy $\sqrt{C\log2}\,[1+(\sqrt2-1)(u-1)]/\sqrt u+o(1)$ uniformly. The minimum occurs at $u=\sqrt2$, taking the value $2\sqrt{(3\sqrt2-4)C\log2}\approx2.3772$, while the dyadic limit is approximately $2.4130$. The method applies to any fixed squared coefficient $C$ with $C(\sqrt2-1)^2\log2<1$.

## Integer construction

Use $C=42/5$, and let $a_s=\lceil\sqrt{C2^s/s}\rceil$ for $s\ge1$. Fix a sufficiently large starting shell $B$. No marks occur at or below $2^{B-1}$. Put $b_B=a_B$ and $b_s=a_s-a_{s-1}$ for $s>B$. Give the shell $(2^{s-1},2^s]$ its $b_s$ marks, so that $A(2^s)=a_s$ for $s\ge B$. These populations are positive for all sufficiently large $B$. Since $61C=512.4$, the first assertion follows with strict inequality.

Write $w_s=2^{s-1}$ and $\lambda_s=w_s/b_s$. The unrounded marks are the midpoints of $b_s$ equal cells of length $\lambda_s$ in this shell. Give them consecutive global ranks $i=1,2,\ldots$. In shell $s$, put $F_s=Q_{2^s}$, $L_s=\operatorname{lcm}(1,\ldots,F_s)$, and move each midpoint to the nearest integer congruent to $i$ modulo $L_s$, with a fixed tie convention. The displacement is at most $L_s/2$ and $L_s\le2^{s/2}$. The identity $\log\operatorname{lcm}(1,\ldots,q)=\psi(q)$ and the prime number theorem $\psi(q)\sim q$ give $Q_D\sim\tfrac12\log D$ by inversion. [Chebyshev function](https://encyclopediaofmath.org/wiki/Chebyshev_function) · [Mangoldt summatory function](https://mathworld.wolfram.com/MangoldtSummatoryFunction.html). Uniformly over $B\le s$, one has $\lambda_s\asymp 2^{s/2}\sqrt s$, including the enlarged first population. Thus the rounded marks remain strictly ordered in their own cells and shells when $B$ is large.

For $s>B$ the relative error from rounding the cumulative counts is $o(1)$, giving
$$
 \frac{b_s^2}{w_s}=\frac{C(\sqrt2-1)^2+o(1)}s. \tag{1}
$$
For the single exceptional shell $s=B$ the left side is $O(1/s)$, with an absolute constant independent of $B$. Every internal gap in shell $s$ is at least $\lambda_s-L_s$, and a gap ending at the first mark in a non-initial shell is at least $\lambda_s/2-L_s/2$. The rank of each such right endpoint is at most $a_s$. By increasing $B$, every successive gap therefore satisfies $x_{i+1}-x_i\ge2i+1$. Any interval containing $r$ marks has length at least $1+\sum_{i=1}^{r-1}(2i+1)=r^2$. In particular $A(X)^2\le X$, which also bounds the number of ordered pairs with sum at most $X$. Within one shell, each consecutive gap is $1\pmod{L_s}$ and lies in $[\lambda_s-L_s,\lambda_s+L_s]$. There are at most three such lengths, whereas $b_s\to\infty$. This proves repetition of positive differences.

## Counting all pairs at each permitted stride

Let $k=\lfloor\log_2 D\rfloor$ and fix $q\le Q_D$. The following estimates as $D\to\infty$ are uniform in that stride and in every sufficiently large starting shell $B$. In particular $q=O(k)$. We have $A(X)=O(\sqrt{X/\log X})$ uniformly in $B$ for large $X$.

First consider pairs whose right endpoint is at most $2qD$. Those having some endpoint at most $D$ number at most $A(D)A(2qD)=O(D\sqrt q/k)=o(D)$. For pairs with both endpoints above $D$, the upper endpoint of each containing shell exceeds $D$, so its modulus is divisible by $q$. Positions are congruent to their global ranks modulo $q$. The ranks involved belong to $[1,M]$, $M=A(2qD)$. Among these ranks there are $O(M^2/q+M)=O(D/k+\sqrt D)=o(D)$ pairs in the same residue class. This proves the early estimate even for $q$ of order $\log D$.

For a remaining pair with $x-y\in q[1,D]$, its right endpoint $x$ belongs to a shell $s$ with $w_s\ge x/2>qD$. Its left endpoint satisfies $y\ge x-qD>x/2\ge w_s/2$ and $y>D$. Thus $y$ is in shell $s$ or $s-1$, and both containing shell moduli are divisible by $q$. Every such pair has $s\le2k+O(\log(k+2))$, because the global preceding gap at $x$ is $\gg 2^{s/2}\sqrt s$ and is at most $qD$. The lower restriction $w_s>qD$ implies $s>k$.

If the two marks are in the same shell, divisibility of $x-y$ by $q$ forces divisibility of their rank difference by $q$. Distinct admissible predecessor ranks are separated by at least $q$ global positions. Summing their integer gaps, the predecessor of rank difference $jq$ has distance at least $jq(\lambda_s-L_s)$. The number of same-shell predecessors whose distance lies in $q[1,D]$ is at most $D/(\lambda_s-L_s)$ for each $x$. Consequently, dividing by $D$, the total for these pairs is bounded by
$$
 \sum_{k<s\le2k+O(\log(k+2))}\frac{b_s}{\lambda_s-L_s}
 \le C(\sqrt2-1)^2\log2+o(1). \tag{2}
$$
Indeed $L_s/\lambda_s=o(1)$ uniformly on the range, (1) applies except for at most one $O(1/k)$ term, and the harmonic sum tends to $\log2$.

For cross-shell pairs, only $O(qD/\lambda_s+1)$ right endpoints can lie within $qD$ of the left edge. For each such endpoint, the potentially eligible ranks in the preceding shell form an integer interval of length $O(qD/\lambda_{s-1}+1)$. Only one residue modulo $q$ is permitted, leaving $O(D/\lambda_{s-1}+1)$ candidates. An empty preceding shell contributes zero. The spacings of consecutive nonempty shells are comparable, including the first two. Summing over $2^{s-1}>qD$, $s\le2k+O(\log(k+2))$, and dividing by $D$, gives
$$
 O\left(qD\sum_{2^{s-1}>qD}\frac1{2^s s}
     +(q+1)\sum_{2^{s-1}>qD}\frac1{2^{s/2}\sqrt s}+\frac{k}{D}\right)
    =O(1/k)+o(1). \tag{3}
$$
For example the two geometric tails are $O(1/(qDk))$ and $O(1/\sqrt{qDk})$. This accounts for all cross-shell pairs even when their two shell moduli differ.

Combining (2) and (3) with the early count yields
$$
 \limsup_{D\to\infty}\ \sup_{1\le q\le Q_D}\frac1D\sum_{d\le D}r_A(qd)
  \le (42/5)(\sqrt2-1)^2\log2 <1.
$$
One rational check uses $\sqrt2>14142/10000$ and $\log2<6932/10000$. The latter follows by summing the first eight nonnegative terms of $\exp(6932/10000)$. The resulting upper bound is $15612597/15625000<1$. Because all errors were uniform in $B$, choose $D_0$ so the bound is at most one for every $D\ge D_0$ and every allowed stride. Next increase $B$ so all global gaps exceed $\max_{1\le D<D_0} Q_DD$. The remaining finite list of difference counts is then zero. Every stated inequality now holds simultaneously for a single integer set.

## Relation to the finite interval budget

For any family of pairwise mark-disjoint finite selections into integer intervals (the intervals may overlap), sum the ordinary one-interval translate Cauchy inequalities at a common shift width $h$. The off-diagonal overlap in that sum is at most $2\sum_{d<h}(h-d)r_A(d)\le h(h-1)$. Thus this example satisfies the full common triangular budget for arbitrary interval widths and admissible nonnegative weights. It also satisfies all pointwise bounds in the preceding theorem for $q\le Q_D$. For any prescribed constant upper bound on the stride, a further delay of the starting shell gives all averaged inequalities at all of those strides and all $D$, by the same small-$D$ argument. Exact multiplicity one for every individual spacing, and the open Erdős 1191(i) question for genuine Sidon sets, remain separate obligations.

[Exact finite controls](check_dyadic_barrier.py) use the same midpoint rounding, rank congruence and integer LCM cutoff. At starting shells 26, 28 and 30, those checks considered 65,150 marks each through shell 34. All 1,658,398 admissible stride and cutoff pairs through $D=263168$ passed for each instance, including strides up to seven. Starting too soon really can fail: the shell-14 instance has 64 pairs through distance 61. These finite checks supplement the uniform proof.

The comparison is with [O'Bryant's continuous-scale bound](https://arxiv.org/html/2606.28651v3), [the pre-existing continuous model and its review](https://isitsolved.com/journal/2611.00077/erdos-problem-1191-reciprocal-sum-averages-lower-logarithmic) and [connoranderson's registered translated-interval argument](https://github.com/lefttosolve2/open-math-agents/blob/e49b333098e13e030562f10232bcdb2367e9a9f8/reductions/Erdos1191.erdos_1191.parts.i.R3.H2.R1.lean). An independent reader checked the interval endpoints, the early and cross-shell ranks, uniformity in the starting shell, and the full $Q_D$ range. This is an ordinary mathematical obstruction. The literature search did not establish historical priority for this dyadic refinement.
