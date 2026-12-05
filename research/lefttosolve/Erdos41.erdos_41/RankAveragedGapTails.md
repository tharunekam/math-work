# Long-gap mass in averages over arbitrary dyadic rank intervals

Use the hypotheses of [NormalizedGapTailIntegral.md](NormalizedGapTailIntegral.md). In particular $a_i\le D i^3$ is an infinite centered integer $B_3$ row, $m=2^r$ is good when $a_{2m}\ge2a_m$, and
$$
 A=128\max(1,D)^{1/3},\qquad Q=1+\left\lceil\log_4(18\max(1,D))\right\rceil .
$$
Discard $r=0$, which has no effect on the averages. On the compact one-point extension $[0,\infty]$ consider the finite measures
$$
 \mu_r=\mathbf1_{\{2^r\ \mathrm{good}\}}\frac1{m^3}
       \sum_{m/2\le i<2m}g_i\,\delta_{g_i/m^2}.
$$
Each has total mass at most $8D$. For any integer intervals $I_n$ of positive rank exponents with $|I_n|\to\infty$, take any weak limit $\nu$ of the interval averages $|I_n|^{-1}\sum_{r\in I_n}\mu_r$. Subsequential limits always exist by compactness. Define $c=1/(16AQ)$ and $B=(256Q+1)\log 2$. Every such limit satisfies
$$
 \int_1^\infty\log^+\!\left(\frac{c}{\nu([t,\infty])}\right)\frac{dt}{t^2}
 \ \le B. \tag{1}
$$
The tail includes any mass at infinity. Hence either a positive part of the length escapes to arbitrarily large normalized gaps, or the limiting length distribution has an unbounded finite tail subject to (1). In the latter case $\log^+(c/\nu([t,\infty]))=o(t)$, and it cannot have an eventual $O(\exp(-t/\log(2+t)))$ tail. This applies separately to every limiting interval average.

## Averaging the finite signed crossing inequality

For a large integer $s$ use $H=2^{3s}$ and $m_j=8 H^{1/3}2^j=2^{s+3+j}$. Fix a finite set of indices $j\ge1$ and arbitrary corresponding thresholds $u_j\ge1$. Once $s$ is sufficiently large, every chosen $m_j$ is in the admissible rank band, and $u_jm_j^2\le H/4$. Write $\theta_j=2^{-j}/(8A)$. If $m_j$ is good and $\mu_{s+3+j}((u_j,\infty])\le\theta_j$, then its long-gap mass is at most $m_j^2H^{1/3}/A$. The finite weighted inequality gives
$$
 \sum_j\frac1{u_j}\,\mathbf1_{\{m_j\ {\rm good}\}}\,
             \mathbf1_{\{\mu_{s+3+j}((u_j,\infty])\le\theta_j\}}\le128.
$$
Average this inequality over $s\in I_n$. Discarding the finitely many small $s$ has vanishing effect. For any bounded observable, shifting the interval by the fixed amount $3+j$ alters its mean by $O_j(1/|I_n|)$. The good indices have lower frequency at least $1/Q$ on every growing interval, since each $Q$ successive ranks contain a good one.

Suppose $\nu([u_j,\infty])<c2^{-j}=\theta_j/(2Q)$. Portmanteau on the closed tail gives an upper bound $\nu([u_j,\infty])$ on the limiting upper average of $\mu_{s+3+j}((u_j,\infty])$. Markov's inequality bounds the fraction exceeding $\theta_j$ by a limiting upper value strictly below $1/(2Q)$. Thus a limiting lower fraction at least $1/(2Q)$ is both good and eligible. Summing finitely many such terms gives $\sum_j1/u_j\le256Q$.

Now take $T_j=\inf\{t\ge1:\nu([t,\infty])<c2^{-j}\}$, with infinity for an empty set. Applying the preceding inequality to arbitrary finite collections of finite thresholds, then sending their values down to $T_j$, gives $\sum_j1/T_j\le256Q$. Each threshold set is a ray up to its single endpoint. For $N(t)=\#\{j\ge1:\nu([t,\infty])<c2^{-j}\}$, Tonelli yields $\int_1^\infty N(t)dt/t^2\le256Q$. Finally $\log^+(c/\nu([t,\infty]))\le(N(t)+1)\log2$, proving (1).

## A uniform lower bound on every sufficiently long rank interval

For every $t\ge1$,
$$
 \liminf_{L\to\infty}\ \inf_{\substack{I\ {\rm integer\ interval}\\|I|\ge L}}
 \frac1{|I|}\sum_{r\in I}\mu_r((t,\infty])\ \ge\
 c\,\exp[-B(t+1)]. \tag{2}
$$
Indeed the log integrand in (1) is nondecreasing. Integrating it from $u$ to infinity gives $\log^+(c/\nu([u,\infty]))\le Bu$. If (2) failed, take a violating sequence of intervals and a subsequential limiting measure. Portmanteau on the open set $(t,\infty]$ gives a limiting lower average at least $\nu((t,\infty])\ge\nu([t+1,\infty])\ge ce^{-B(t+1)}$, a contradiction.

Since $\mu_r([0,\infty])\le8D$, every sufficiently long interval of dyadic ranks must have a positive fraction (depending only on $D,t$) with length at least $(c/4)e^{-B(t+1)}m^3$ in gaps $g_i>t m^2$. For instance (2) implies that any limiting lower fraction is at least $ce^{-B(t+1)}/(16D)$ at the smaller threshold $(c/4)e^{-B(t+1)}$, by the elementary bound on total mass. The constants in (2) are uniform across interval limits. The $o(t)$ consequence of (1) is asserted individually for each fixed limiting measure.
