# Finite rate for moving spatial windows

Use the hypotheses of MovingWindowSingularity.md, with $cX^{1/3}\le N_A(X)\le CX^{1/3}$ for $X\ge X_0\ge1$. Let $r=2^k$, $R=r^3$, $k\ge0$. In each shell choose an arbitrary real $b$ and partition $[b,b+R)$ into $r$ half-open bins of length $r^2$. Fix $0<\varepsilon,\rho\le1$. In any $n\ge n_0$ consecutive shells fewer than $\rho n$ shells can have $\varepsilon r$ occupied bins, even when each shell chooses its own worst center. The threshold below depends only on $c,C,X_0,\varepsilon,\rho$. Only the stated finite prefix count bounds at the old scales used below are needed.

Choose $\gamma=\min(1/2,(c/(4C))^3)$, $B=2+\lceil\log_8(1/\gamma)\rceil$, $p=\varepsilon/8$, $J=\lceil200\log(2/p)\rceil$, $d_0=0$. For $0\le j<J$ set
$$
u_j=d_j+\lceil\log_2(100/p^2)\rceil,\quad
\delta_j=2^{-u_j},\quad m_j=(c/2)\delta_j^{1/3},\quad
s_j=\lceil\log_2(32/(\gamma\delta_j))\rceil,
$$
$$
T_j=\lceil200BJ/(\rho p^2m_j)\rceil,\qquad d_{j+1}=s_j+T_j+6.
$$
With $\delta_*=\delta_{J-1}$, take
$$
k_0=3+\left\lceil\max\left(d_J+3,\log_2(8/p),\tfrac13\log_2(X_0/(\gamma\delta_*))\right)\right\rceil,
\qquad n_0=\lceil4(k_0+1)/\rho\rceil.
$$

Take a rich shell with $k\ge k_0$. Choose one true vertex from each occupied bin. Removing bins whose chosen vertex is at most $pR$ loses at most $pr+2$ bins, since all vertices are nonnegative. In coordinates relative to the moving starting point and divided by $R$, let $f$ be the indicator of the surviving bins in $[0,1]$. Its integral is at least $p$. Each surviving bin has mass $1/r$ and its mass moves to its chosen true vertex by at most $1/r$ in these coordinates.

Write $F_d$ for the dyadic interval averages of $f$ at resolution $2^{-d}$, extended by zero. As in EffectiveCubicCellSparsity.md, with $E_j=\|F_{d_j}\|_2^2$ some stage satisfies $E_{j+1}\le1.01 E_j$. Indeed $E_0=(\int f)^2$, $E_J\le\int f$, and $(1.01)^J>1/p$. Orthogonality gives $\|F_{d_{j+1}}-F_{d_j}\|_2\le0.1\sqrt{E_j}$. The coarse step function varies only across bin boundaries under a small translation, so its autocorrelation at $|v|\le 2^{-d_j}p^2/10$ is at least $4E_j/5$. Replacing both factors by the finer averages costs less than $0.21E_j$ by Cauchy. The fine autocorrelation is consequently at least $p^2/2$ throughout this interval.

At this stage take *all* old vertices in $[\gamma\delta_j R,\delta_jR]$. Giving each mass $1/r$ supplies at least $m_j$ by the two cumulative count bounds. For $l=s_j,\ldots,s_j+T_j-1$, put $\theta=2^{-l}$. Each normalized old vertex $x$ has $x\ge32\theta$ and $x+\theta/2\le 2^{-d_j}p^2/10$. Integrating the fine autocorrelation over the length-$\theta$ interval centered at $x$ gives at least $\theta p^2/2$. Transport each fine coordinate back to $f$ within its fine bin, then to the actual target vertex. Each of the two coordinates moves at most $2^{-d_{j+1}}+1/r\le\theta/8$. The starting point of the moving target cancels from their difference. Thus the number $C_{k,l}$ of resulting actual ordered triples with $|x_0+y_0-z_0|\le R\theta$ is at least $m_j p^2 R\theta/2$. Here $z_0\ne y_0$ since $x_0\ge32R\theta$, and $z_0\ne x_0$ since every retained $y_0>pR>R\theta$. All signed records are proper, including $x_0=y_0$ where applicable.

Each surviving rich shell contributes at least $100BJ/\rho$ to $\sum_l C_{k,l}/(R2^{-l})$. Regroup by $h=3k-l\ge0$. A given signed integer $q$ determines its proper unordered positives and negative vertex. There are at most two choices for its old positive entry. For each fixed stage $j$, the old-annulus condition permits at most $B$ values of $k$ for that choice, regardless of target centers. At fixed $h,k$ the exponent $l$ is unique. Thus each absolute column costs at most $2BJ(2\cdot2^h+1)/2^h\le6BJ$. The number of absolute columns is at most $3n+d_J+2\le4n$. If $\rho n$ shells were rich, discarding $k<k_0$ would leave at least $\rho n/2$ of them, for a total cost at least $50BJ n$, exceeding the common budget $24BJ n$. This proves the finite assertion.

## Quantitative clearance

For fixed $c,C,X_0$ there are constants $C_1,a>0$ such that the supremum occupied-bin fraction has mean at most $F(n)=C_1\exp(-a\log^* n)$ on every $n$ consecutive shells. To check inversion choose $\varepsilon=\rho=1/u$. The displayed recursion is bounded by $d_{j+1}+1\le2^{P(d_j+1)}$ with $P$ polynomial in $u,J$ times a constant depending only on $c,C,X_0$; increasing $P$ gives the same upper bound for $n_0$ at the last stage. Each recursion therefore costs at most three base-two exponential iterations started from $\max(P,d_j+1,4)$. Since $J=O(\log(2u))$, $\log^* n_0\le C_2\log(2u)$, giving the claimed rate on choosing $u=\exp(\log^* n/(4C_2))$ and treating bounded $n$ by the constant.

Fix a bounded multiple of the window length $R$. Thickening $A$ by $Hr^2$ in a translated such window covers at most $2H+3$ times the number of occupied bins in a bounded number of unit windows when $r>2H$. The proportion of excluded dyadic shells with $r\le2H$ is at most $O(\log(2H)/n)$. Consequently the worst normalized thickened volume has mean $O(HF(n)+\log(2H)/n)$ for $H\ge1$. The selected-label inequality of FinitePairClockTransport.md and Cauchy on the shell average show that the worst normalized number of true pair sums within such distance of the translated target is
$$O\left(1/n+\sqrt{HF(n)+\log(2H)/n}\right)$$
under the source-size and output-localization hypotheses of MovingWindowSingularity.md. Integer-site counts use an extra single site in the thickening, changing only constants.

In particular, $H$ may grow as $\exp(a'\log^*n)$ for any $0<a'<a$. For the same-source model with arbitrary real translation and $0<p_0<1/2$, the normalized reciprocal moment from TranslatedRankClearance.md is $O_{p_0}(F(n)^{p_0(1-2p_0)})$ for large $n$. Split at clearance $H r^2$ with $H=F(n)^{-(1-2p_0)}$. Away from the strip the integrand is at most $H^{-p_0}$; on the strip use the uniform bound on $\mathbb E Z^{1/2}$ and Hölder exponent $1/(2p_0)$, then Jensen over shells. Boundary terms $O(\log(2H)/n)$ are smaller than the displayed rate. The case $p_0=1/2$ admits the cancellation example in the preceding note. None of these finite estimates settles the unrestricted root.
