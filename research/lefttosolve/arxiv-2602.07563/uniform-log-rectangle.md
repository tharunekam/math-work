# A uniform logarithmic improvement for the full matching disk

There are absolute constants $C,k_0$ such that Wästlund's exponential matching integral has no zero in $|z|<mn/k$ whenever $m,n\ge k\ge k_0$ and
\[
                     \max(m,n)\ge C\frac{k^2}{\log k}.
\]
The estimate holds throughout the open disk, including arbitrary approaches to the pole as the shorter dimension approaches saturation. We prove a single quantitative approximation across those two limits. It strengthens the [square-root logarithmic estimate](uniform-log-square-root-rectangle.md).

By board transposition assume $m\ge n\ge k$. Put $u=kz/(mn)$, $\theta=k/m$, $\lambda=k^2/m$ and $\beta=(n-k)/n$. It is enough to work with $\theta\le1/30$. Use the [exact death-count moment rows and their stationary translation](uniform-quadratic-rectangles.md). Their normalized terminal polynomial is
\[
 Z(w)=\sum_{d=0}^k\binom kd\theta^d v_{k,d} w^d,\qquad r_j=v_{j,1},\quad r_0=0.
\]
The matching transform equals $Z(1)$ times the nonzero no-death contribution. We show that for some absolute $B,C_0$ and every complex mark $w$,
\[
 |Z(w)-e^{\lambda r_k w}|
 \le C_0\frac{\log^2(2k)}{k}\exp(B\lambda |w|).
 \tag{1}
\]

## A uniform bound on degree-one increments

Set $a_j=nj/[k(n-k+j)]$, $x_j=1-a_j u$, $h_j=(j/k)/(1-j/m)$ and $G_j=(j-1)x_j/(1-j/m)$. The first-moment row satisfies $(1+G_j)r_j=G_j r_{j-1}+h_j$. With $h_0=0$ write $s_j=r_j-r_{j-1}$. Then $s_1=h_1$, and subtraction of consecutive rows gives
\[
 s_j=B_j s_{j-1}+\frac{\Delta h_j}{1+G_j},
 \qquad B_j=\frac{G_{j-1}}{1+G_j},\qquad j\ge2.
 \tag{2}
\]
This increment equation was suggested by the independent coordinator. Its disk contraction uses the ordering $m\ge n$. Indeed, apart from a nonnegative factor independent of $u$, $B_j=(1-a_{j-1}u)/(1-b_j u)$ with $b_j=(j-1)a_j/[j(1-1/m)]$. For $j\ge2$,
\[
 \frac{b_j}{a_{j-1}}=\frac{n-k+j-1}{n-k+j}\frac{m}{m-1}\le1.
\]
The modulus of this ratio on the closed disk is largest at $u=-1$ (at a removable equality use the constant ratio). At that point $G_{j-1}(-1)\le G_j(-1)$ since both $(j-1)/(1-j/m)$ and $a_j$ are increasing. Thus $|B_j|\le1$, including $B_2=0$. Throughout, $0<\Delta h_j\le 2/k$ and $\Delta h_j$ increases with $j$.

If $\beta\ge1/2$, then
\[
 \Re G_j\ge (j-1)(1-a_j)\ge (j-1)(1-j/k)/2.
\]
Splitting the harmonic sum at $k/2$ gives $\sum_{j=2}^k |1+G_j|^{-1}\le C_1\log(2k)$. Iterating (2) proves $|s_j|\le C_2\log(2k)/k$ in this range.

If $\beta\le1/2$, the denominator $H_j=1+G_j-G_{j-1}$, $j\ge2$, has positive real part bounded away from zero. To see this, put $U_j=(j-1)/(1-j/m)$ and $V_j=U_j a_j$. Then $H_j=1+\Delta U_j-u\Delta V_j$. The sequence $V_j$ is nondecreasing. At real $u=1$ write $G_j(1)=(k-j)K_j$, with
\[
 K_j=\frac{(j-1)(n-k)}{k(n-k+j)(1-j/m)} .
\]
Here $K_j$ is nonnegative and nondecreasing and $K_k\le\beta/(1-\theta)$. Thus $\Re H_j\ge1+G_j(1)-G_{j-1}(1)\ge1-\beta/(1-\theta)>0.48$.

Both $\Delta U_j$ and $\Delta V_j$ are nonnegative, nondecreasing and bounded by an absolute constant. For $U$ this follows by differentiation. For $V$ put $b=n-k$ and use
\[
 V_j=\frac{n}{k}\frac1{1-j/m}\left[j-(b+1)+\frac{b(b+1)}{j+b}\right].
\]
The bracket equals $j(j-1)/(j+b)$ and is nonnegative, nondecreasing and convex on $[1,k]$, with derivative at most one. The other factor is positive, nondecreasing and convex, $n/k\le2$ here, and $\theta\le1/30$. The product is convex and its derivative on this interval is bounded absolutely. Hence $\sum_{j=3}^k|H_j-H_{j-1}|\le C_3$.

Define $p_j=\Delta h_j/H_j$ for $j\ge2$. The preceding estimates and monotonicity of $\Delta h$ imply
\[
 \max |p_j|+\sum_{j=3}^k |p_j-p_{j-1}|\le C_4/k.
\]
Because $1-B_j=H_j/(1+G_j)$, equation (2) is $s_j=B_js_{j-1}+(1-B_j)p_j$. At $j=2$, $s_2=p_2$, and subsequently $|s_j-p_j|\le |s_{j-1}-p_{j-1}|+|p_j-p_{j-1}|$. Hence $|s_j|\le C_5/k$ for $\beta\le1/2$. Combining the ranges gives
\[
     \max_{1\le j\le k}|r_j-r_{j-1}|\le C_6\log(2k)/k.
 \tag{3}
\]

## Subtracting translated pure powers

The elementary [away-from-pole estimate](quantitative-rectangle-away-pole.md) already implies (1) on $|u|<2/3$, with an enlarged absolute $B$ absorbing its quadratic prefactor. Suppose $2/3\le|u|<1$. Write $P_j=B'_j/(u-\theta B'_j)$ with $B'_j=(n-k+j)/n$. We have $|P_j|\le2$, $|P_j-P_{j-1}|\le2/k$, and set $P_0=P_1$. Let $w_{j,d}$ be the binomial translation of $v_{j,\bullet}$ by $-P_j$. Put $g_j=r_j-P_j$. The original estimates give $|r_j|\le7$ at all stages. The stationary centered row with the preceding sequence shifted to the new center is
\[
 w_{j,d}=T\left[(1-y)\widetilde w_{j-1,d}-yP_j\widetilde w_{j-1,d-1}\right],\quad y=d/j,
\quad T=(1+d\gamma_j)^{-1},\quad \gamma_j=(a_j u/j-1/m)/x_j .
\tag{4}
\]
It satisfies $|T|\le3$, $|T(1-y)|\le1-y/3$. At $d=j$ the first term vanishes identically.

Compare $w_{j,d}$ to $g_j^d$. The shifted pure powers from the old stage are precisely $a^d$, where $a=r_{j-1}-P_j$; write $g=r_j-P_j$. The degree-one equation says $\gamma_j g=(1-1/j)a-P_j/j-g$. Before multiplication by $T$, the defect in (4) of the trial powers is therefore
\[
 a^d-g^d-d(a-g)g^{d-1}
  -\frac dj\{a(a^{d-1}-g^{d-1})+P_j(a^{d-1}-g^{d-1})\}.
\]
Since $|a|,|g|\le9$ and $|a-g|=|s_j|$, its modulus is bounded by $C_7d^2 10^d(|s_j|^2+|s_j|/j)$ for $d\ge2$, by the integral Taylor remainder on the segment $[a,g]$. At $d=j$ this expression follows from the same algebra, with the hypothetical $a^d$ on the old upper boundary multiplied by $1-y=0$. No unknown moment outside its row is used. At $d=0,1$ the coefficient error is zero.

Fix $M=1000$ and define $E_j=\max_{0\le d\le j}|w_{j,d}-g_j^d|/M^d$, with $E_0=0$. Shifting old errors to the new center costs at most $M^l(1+2/(kM))^l E_{j-1}$ at any required degree $l$. For $d\le j\le k$, the factor is bounded by $1+3d/(kM)$ after removal of $M^l$. Consequently the part of the new error in (4) inherited from old errors, divided by $M^d$, is bounded by
\[
 \left[1-y/3+3d/(kM)+(6/M)y(1+3/M)\right]E_{j-1}\le E_{j-1}.
\]
Since $\sup_{d\ge2}d^2(10/M)^d<1$ and $|T|\le3$, the local defect yields
\[
 E_j\le E_{j-1}+C_8(|s_j|^2+|s_j|/j).
\]
Sum this inequality and use (3), including the harmonic sum in its second term. Then $E_k\le C_9\log^2(2k)/k$. Reversing the terminal translation gives
\[
                |v_{k,d}-r_k^d|\le(M+2)^d C_9\log^2(2k)/k
                 \qquad(0\le d\le k).
\tag{5}
\]

Finally $\binom kd\theta^d=(\lambda^d/d!) (k)_d/k^d$. The falling-factorial correction differs from one by at most $d(d-1)/(2k)$, also for $d>k$ if the factor is set to zero. Summing (5) with the factorial weights and using $|r_k|\le7$ proves (1), because the remaining term $(7\lambda |w|)^2 e^{7\lambda |w|}/(2k)$ is absorbed by its right hand side with sufficiently large $B$. At $w=1$, $|\exp(\lambda r_k)|\ge e^{-7\lambda}$. The relative error in (1) tends uniformly to zero for $\lambda\le c\log k$ with any sufficiently small absolute $c>0$. This proves the stated dimension bound.
