# A uniform square-root logarithmic improvement for the full matching disk

There are absolute constants $C,k_0$ such that, for every integer $k\ge k_0$ and every $m,n\ge k$,
\[
 \max(m,n)\ge C\,k^2/\sqrt{\log k}
 \quad\Longrightarrow\quad F_{k,m,n}(z)\ne0\qquad(|z|<mn/k).
\]
This gives an explicit order of growth for the [previous qualitative subquadratic bound](uniform-rectangle-poisson.md). The argument allows the shorter dimension to equal $k$, and the complex argument can approach the first pole at an arbitrary rate.

Transpose the board as needed. Set $u=kz/(mn)$, $\theta=k/m$, $\lambda=k^2/m$, $\beta=(n-k)/n$, $L=\lfloor\sqrt{\log k}\rfloor$, and $t=e^{-L/100}$. It suffices to prove the conclusion for $\lambda\le cL$ with some sufficiently small absolute $c>0$. All estimates below are uniform over these parameters. In particular $\theta\le1/30$ for all sufficiently large $k$. Constants in an $O(\cdot)$ bound have no dependence on the parameters or on a degree $d$ unless stated. All logarithms are natural.

## The moment rows

Write $v_{j,d}=Q_{j,d}/[\binom jd\theta^d]$ for the binomial-normalized death coefficients relative to the no-death contribution. Use $r_j=v_{j,1}$, $r_0=0$, $v_{j,0}=1$, $a_j=nj/[k(n-k+j)]$, $x_j=1-a_j u$, and
\[
 D_{j,d}=(1-d/j)x_j+(d/j)(1-j/m),\quad T_{j,d}=x_j/D_{j,d},\quad A_{j,d}=(1-d/j)T_{j,d}.
\]
The normalized transform is $Z=\sum_{d=0}^k\binom kd\theta^d v_{k,d}$. The no-death factor multiplying $Z$ never vanishes in the open disk. The [exact row and binomial translation](uniform-quadratic-rectangles.md) give
\[
 |v_{j,d}|\le7^d,\quad |T_{j,d}|\le3,\quad |A_{j,d}|\le1-d/(3j).
 \tag{1}
\]
At degree one let $A_j=A_{j,1}$, $h_j=(j/k)/(1-j/m)$ and $G_j=(j-1)x_j/(1-j/m)$. Then
\[
 r_j=A_jr_{j-1}+(1-A_j)h_j,\qquad G_j=A_j/(1-A_j).
 \tag{2}
\]

For $|u|\ge 2/3$ use the center $P_j=B_j/(u-\theta B_j)$ with $B_j=(n-k+j)/n$. Its modulus is at most 2, and its consecutive differences have modulus at most $2/k$, by differentiating in $B\in[0,1]$. Set $w_{j,d}=\sum_{l=0}^d\binom dl(-P_j)^{d-l}v_{j,l}$, so $|w_{j,d}|\le9^d$. If $s_l$ is the old centered sequence translated by $P_{j-1}-P_j$, the exact row is
\[
 w_{j,d}=A_{j,d}s_d-(d/j)T_{j,d}P_js_{d-1}.
 \tag{3}
\]
For $d=j$ the first term is zero and $s_j$ is unnecessary. By reversing the terminal translation,
\[
 Z=(1+\theta P_k)^k
 \sum_{d=0}^k\binom kd
 \left(\frac{\theta}{1+\theta P_k}\right)^d w_{k,d}.
 \tag{4}
\]
Here $|1+\theta P_k|\ge1/2$.

We use the [quantitative degree estimate](quantitative-rectangle-away-pole.md) also for a prefix. If $|x_i|\ge\eta/2$ and $|D_{i,1}|\ge3\eta/8$ at all $1\le i\le j$, its proof through equation (3) gives
\[
 |v_{j,d}-r_j^d|\le d^2(500/\eta^2)^d j^{d-1}/k^d,\qquad 2\le d\le j.
 \tag{5}
\]
Indeed these are the only lower bounds on the individual pivots used for the prefix induction. For $d=1$ the difference is zero. For every fixed absolute $M$, the tails $\sum_{d>L}(M\lambda)^d/d!$ are at most $2(eMc)^{L+1}$ once $eMc\le1/2$, by $d!\ge(d/e)^d$. We will shrink $c$ a finite number of times.

## Arguments separated from the pole

If $|1-u|\ge t^3$, the pivot conditions of (5) hold with $\eta=t^3$. For $d\le L$, $d^2(500t^{-6})^d/k\le k^{-3/4}$ for all sufficiently large $k$, since $6L^2/100\le0.06\log k$ and $L\log500+2\log L=o(\log k)$. Compare $Z$ with $e^{\lambda r_k}$. The errors through degree $L$ sum to at most
\[
 k^{-3/4}e^\lambda+\frac{(7\lambda)^2}{2k}e^{7\lambda},
\]
using $0\le 1-(k)_d/k^d\le d(d-1)/(2k)$. Each of the two remaining tails is bounded with $M=7$. Since $|e^{\lambda r_k}|\ge e^{-7\lambda}$, the relative error tends to zero after taking $c$ sufficiently small. This treats degrees approaching $\sqrt{\log k}$ before summing, so the rapidly growing constant in (5) never enters an exponential in $\lambda$.

## Terminal pole with $\beta\ge t$

Suppose $\epsilon=|1-u|<t^3$ and $\beta\ge t$. Put $j_0=\lfloor(1-t)k\rfloor$. For $j\le j_0$,
\[
 1-a_j=\frac{\beta(1-j/k)}{\beta+(1-\beta)j/k}\ge t^2.
\]
Thus $|x_j|\ge t^2$. Also $D_{j,1}=(1-1/m)(1-b_j u)$ with $0\le b_j\le a_j$, so $|D_{j,1}|\ge(1-1/m)t^2$. At $j_0$ the estimate (5) with $\eta=t^2$ gives error $\le k^{-3/4}$ uniformly through degree $L$.

For $k/2\le j\le j_0$, the bound $\epsilon\le1-a_j$ gives $\Re G_j\ge |G_j|/2$. Also $|G_j|\le 3(k-j)$ because $1-a_j\le1-j/k$, $j\le k$, and $\theta\le1/30$. Consequently
\[
 1-|A_j|=\frac{1+2\Re G_j}{|1+G_j|(|1+G_j|+|G_j|)}
 \ge\frac1{2(1+|G_j|)}\ge \frac1{8(k-j+1)} .
\]
The product of these contractions from stage $l+1$ through $j_0$, for $l\ge k/2$, is at most $C_1[(k-j_0+1)/(k-l+1)]^{1/12}$ by harmonic summation. Equation (2) gives $|r_j-h_j|\le |A_j|(|r_{j-1}-h_{j-1}|+C_2/k)$. Summation of the product bound (the exponent $1/12$ is less than one) yields $|r_{j_0}-h_{j_0}|=O(t^{1/12})$. Both $P_{j_0}$ and $h_{j_0}$ differ from 1 by $O(t+\theta+\epsilon+1/k)$. For $1\le d\le L$, translate (5) to obtain
\[
 |w_{j_0,d}|\le C_3^d t^{1/12}+k^{-1/2}.
\]
Indeed the pure powers translate to $(r_{j_0}-P_{j_0})^d$ and the coefficient errors gain at most $3^L$. For the remaining $k-j_0$ stages the translation changes degree $d$ by at most $(9+2/k)^d-9^d$. Equation (3) and $j\ge k/2$ therefore increase $|w_{j,d}|$ by at most $C_4^d d/k$ per stage. At row $k$,
\[
 |w_{k,d}|\le C_5^d(t^{1/12}+dt)+k^{-1/2}\qquad(1\le d\le L).
\]
In (4) the correction through degree $L$ is $O((t^{1/12}+Lt)e^{2 C_5\lambda}+k^{-1/2}e^{2\lambda})$. The tail is bounded with $M=18$ using $|w_{k,d}|\le9^d$. Both bounds tend to zero if $c$ is sufficiently small. The zeroth term in (4) is one.

## Joint saturation and approach to the pole

It remains to take $\epsilon<t^3$, $\beta<t$. Write $\delta=\beta+\epsilon+\theta+1/k$ and $J=\lceil k\sqrt\delta\rceil$. For all sufficiently large $k$, $1/k\le\delta\le3t$, $2\le J<k/2$. On $j\ge J$, $|G_j|\le C_6 k\delta$ because $j(1-a_j)\le n-k\le2k\beta$. For $j>J$, $|\Delta G_j|\le C_7\sqrt\delta$. In fact $|x_j|\le\epsilon+2k\beta/j=O(\sqrt\delta)$, and the exact difference of $a_j$ gives $j|\Delta a_j|\le C_8 k\beta/j$. The difference of $(1-j/m)^{-1}$ costs $O(1/m)$. We also have $|\Delta h_j|\le C_9/k$, $|\Delta^2 h_j|\le C_9/k^2$, and $|P_j-j/k|+|h_j-j/k|=O(\delta)$ there.

The trial sequence $h_j^*=h_j-G_j\Delta h_j$ differs from $h_j$ by $O(\delta)$. Substituting it into (2) gives the one-step defect, up to sign, $A_j[G_j\Delta h_j-G_{j-1}\Delta h_{j-1}]$ of size $O(\sqrt\delta/k)$. By (1), the multiplier product from $J+1$ through $j$ is $O((J/j)^{1/3})$. The initial error is bounded and the sum of all local defects is $O(\sqrt\delta)$. Thus
\[
 |w_{j,1}|=|r_j-P_j|\le C_{10}[(J/j)^{1/3}+\sqrt\delta].
 \tag{6}
\]

A single bound now works at every higher degree. Put $B=1000$ and $E_j=C_{11}[(J/j)^{1/8}+\sqrt\delta+1/k]$ with a sufficiently large absolute $C_{11}$. We claim $|w_{j,d}|\le B^d E_j$ for $1\le d\le j$, $J\le j\le k$. At $j=J$ use (1) after translation, and at $d=1$ use (6). For $d\ge2$ put $a=2/(kB)$, $y=d/j$. By the binomial theorem,
\[
 |s_l|/B^l\le E_{j-1}(1+a)^l+a^l
\]
for $l=d,d-1$ whenever needed. Here the separate $a^l$ accounts for the zeroth moment. Since $(1+a)^d\le1+3d/(kB)$, (1) and (3) give
\[
 |w_{j,d}|/B^d\le
 \left[1-y/3+3d/(kB)+(6/B)y(1+3/B)\right]E_{j-1}
       +a^d+(6/B)y a^{d-1}.
\]
The bracket is at most $1-y/4$. The final terms are at most $14y/(kB^2)$ since $d\ge2$ and $y\ge2/k$. Because $E_{j-1}\ge1/k$, the whole bound is at most $(1-y/5)E_{j-1}\le E_j$. The last comparison uses $((j-1)/j)^{1/8}\ge1-1/(4j)$ for $j\ge2$ and $y\ge2/j$. This completes the induction, including the upper boundary in (3).

At the terminal stage $E_k=O(t^{1/16})$ since $J/k\le\sqrt\delta+1/k$. The correction to the zeroth term in (4) is at most $E_k(e^{2B\lambda}-1)$, which tends to zero for small enough $c$. Every regime now gives $Z\ne0$ uniformly on the entire open unit disk for every sufficiently large $k$. The case with $n$ the longer dimension follows by board transposition.
