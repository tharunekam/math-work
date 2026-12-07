# A nonzero first-pole profile at unequal growing surplus scales

Let $m=k+g$, $n=k+h$, $0\le h\le g$, $g\to\infty$ and $g=o(k)$. Use
\[
 w_0=ng/(km),\qquad \beta_k=(h/k)/w_0,\qquad K=mw_0,\qquad
 a=A/w,\quad A=n(1-u),\quad w=w_0-A/k=w_0/(1+a/k).
\]
Let $R_k=F/[H_0(v/w)^k]$ in the physical reverse normalization of [the closing-surplus cap](CLOSING_SURPLUS_FIRST_POLE_CAP.md), with $v=n/k-A/k$. Assume $\beta_k\to\beta\in[0,1)$. If $Y^\beta$ starts at one and has pure birth rate $\beta j$ at population $j$, define
\[
 W_\beta=\int_0^\infty e^{-t}Y^\beta(t)dt,\qquad
 c_\beta=\gamma+\mathbb E\log W_\beta ,
\]
where $\gamma$ is Euler's constant. Then
\[
                    (k/K)^a R_k(a)\longrightarrow e^{-a c_\beta}.            \tag{1}
\]
For $\beta>0$ convergence is locally uniform, with all fixed derivatives, on $\Re a>-\beta/2$. For $\beta=0$ the same conclusions hold on $|a|-\Re a<1$. In the latter case $c_0=\gamma$. Hence when $\beta\in(0,1)$ every fixed $M$ gives an eventual zero-free physical cap $|1-u|\le M g/k^2$ on the sequence. When $\beta=0$ the theorem gives every compact subset of the stated parabola in the $a$ coordinate, including a neighborhood of every bounded positive real interval. The case $\beta=1$ has a different scale; [the equal-dimension limit](BALANCED_GROWING_SURPLUS_EDGE_LIMIT.md) treats exactly balanced boards.

## Post-first bounds in V time

In V-rate-one time, after $e$ U labels have expired the U rate is
\[
          \lambda_e=\beta_k e+a[1-(1-\beta_k)e/k],\qquad e<k .
\]
Initial V lifetimes are iid standard exponentials. The killing rate is $ed(1+a/k)/K$ and a U removal of a doubly live label incurs $w/v=O_D(g/k)$, uniformly on each compact spectral set $D$. These complex-time-scaled expressions follow as rational identities from the real positive mark. All nonboundary pivots $\lambda_e+d+ed(1+a/k)/K$ are regular on the asserted domains on compact subsets at large rank. For $\beta>0$, use $\Re a>-\beta/2$, $\beta_k\to\beta$ and $d\ge1$. For $\beta=0$, $|a|-\Re a<1$ implies $\Re a>-1/2$.

With the same notation $R_{e,d}$ and $C_d=(1-d/k)R_{1,d}+(d/k)(w/v)R_{1,d-1}$ as in the balanced theorem, uniformly on each such $D$ one has
\[
          |R_{1,d}-1|\le C_D d/K,\qquad
          |R_{1,d}|\le C_D(1+d/K)e^{-c d/K}.                            \tag{2}
\]
The same bounds hold for $C_d$, at all $d\le k$, with an enlarged constant. Here and below zero-coefficient absent terms at $d=k$ are omitted. For $\beta>0$, compare U densities after the first U event with rates $\Re\lambda_e\ge c_D e$, $e\ge1$, incurring total factor at most $\prod_{e\ge1}\sqrt{1+C_D/e^2}$. The real mean count from $e_i$ is at most $C_D(e_i+1)e^{\beta' t}$ for some fixed $\beta'<1$ by the linear drift. For $\beta=0$, instead compare to real rates $\beta_k e+|a|[1-(1-\beta_k)e/k]$. The total factor through time $t$ is then at most $e^{q t}$, $q=|a|-\Re a$; on $D$ choose $\beta'>0$ with $\beta'+\sup_D q<1$. The drift $\le\beta_k e+|a|$ gives the same mean bound with this $\beta'$ at large $k$. In the first case use $q=0$ below.

For any starting state $e_i\ge1$, $d_i\le s_i=k-e_i>0$, the generator source on the constant one is $-ed(1+a/k)/K-\lambda_e(d/(k-e))(1-w/v)$. Condition on the real U count history and use the uniformly chosen labels and independent V expiries: the V survivor mean is $d_i (k-e(t))e^{-t}/s_i$ and the mean fraction of remaining U labels still double-live is at most $(d_i/s_i)e^{-t}$. The source integral from zero to infinity is consequently at most $C_D(e_i+1)(d_i/K+d_i/s_i)$, since $\beta'+q<1$. Duhamel as in the log-free cap gives this bound on $|R_{e_i,d_i}-1|$. The boundary $d_i=0$ has value one. This proves the first part of (2) and gives a continuation majorant $|R_{e_i,d_i}|\le C_D(e_i+1)(1+d_i/K)$. To obtain decay from $(1,d)$, stop after one unit of time. The modulus of the stopped marked weight is at most $\prod_{j=1}^d e^{-c\min(1,V_j)/K}$: $e\ge1$, and a U mark, of modulus at most $1/2$, pays for any omitted unit-time capped cost. Independence of the V lifetimes conditionally on the real U path yields the factor $e^{-c' d/K}$. The continuation is bounded by $C_D(e(1)+1)(1+d/K)$ and the one-unit real U mean is bounded. This proves the second part of (2). The Duhamel identity can equivalently be taken to infinity through the finite triangular semigroup with boundary value one and positive-real-part pivots.

## Real characteristic count and the immigrant clans

Fix $a>0$ real. If $d/K\to y\in(0,\infty)$, the post-first process gives
\[
        R_{1,d}\longrightarrow \mathbb E e^{-yZ},\qquad
        Z=\int_0^\infty e^{-t} I(t)dt ,                                  \tag{3}
\]
where $I$ begins at one and jumps at rate $\beta I+a$. On every bounded time interval the finite U chain can be coupled to converge to $I$ by using common standard exponential holding variables at each count. The limiting pure birth chain is nonexplosive since its rates grow at most linearly. Independently the fraction of the $d$ V lifetimes still alive converges uniformly on each fixed interval to $e^{-t}$ in probability (by the ordinary empirical distribution theorem). A simultaneous U removal before a distinguished V expires has total probability $O_a(d/k)=o(1)$ on the whole time line: the U jump label has uniform original identity, and summing its probability $d e^{-t}/(k-1)$ against expected jump intensity $\le C_a e^{\beta't}$ gives the bound with $\beta'<1$. Thus the penalty may be calculated with the raw V count. The normalized expected contribution after time $T$ to $d^{-1}\int e(t)D_d(t)dt$ is at most $C_a e^{-(1-\beta')T}$ by independent counts and the U drift bound, uniformly in rank. These facts prove (3) for the bounded Laplace test, also for $C_d$. The convergence is uniform when $d/K$ ranges over a compact subset of $(0,\infty)$ in the sense of its continuous limiting function.

Using $P_0=\prod_{j=1}^k j/(j+a)$ and the first-U weights $p_d=a\Gamma(k+1)\Gamma(d+a)/[\Gamma(k+1+a)\Gamma(d+1)]$ from the balanced proof gives $R_k=P_0+\sum_{d\ge1}p_d C_d$. Normalization by $(k/K)^a$, (2), and Riemann convergence as in that proof give the real limit $a\int_0^\infty y^{a-1}\mathbb E e^{-yZ}\,dy$. The omitted small-$d$ tail is $O_a(\delta^a)$ up to $\delta K$; for $d>MK$ the bound is an integrable polynomial times $e^{-c d/K}$.

The original particle in $I$ starts a rate-$\beta$ Yule family, and Poisson immigrants of rate $a$ start independent such families. Their superposition has the stated transition rates. The variable $Z$ is therefore the sum of an independent $W_\beta$ and $\sum_j e^{-S_j}W_{\beta,j}$, where the $S_j$ are the Poisson times. Also $W_\beta\ge1$, $\mathbb E W_\beta=1/(1-\beta)$, so its log moment is finite. Writing $l(y)=\mathbb E e^{-yW_\beta}$, the Poisson exponential formula (or finite-interval conditioning followed by a limit) gives
\[
 \mathbb E e^{-yZ}=l(y)\exp[-a\int_0^y(1-l(t))dt/t] .
\]
Thus the limiting integrand $a y^{a-1}\mathbb E e^{-yZ}$ is exactly the derivative of $y^a\exp[-a\int_0^y(1-l(t))dt/t]$. At zero this expression tends to zero. At infinity, for $W\ge1$,
\[
 \int_0^y(1-e^{-tW})dt/t=\log y+\log W+\gamma+\int_{yW}^\infty e^{-s}ds/s .
\]
The last term tends uniformly to zero as $y\to\infty$. Taking the expectation proves the limit $e^{-a c_\beta}$ on the positive axis, including the case $W_0=1$ at $\beta=0$.

## Complex compactness and the disk consequence

Use the same threshold decomposition $R_k=P_jR_{0,j}+\sum_{d>j}p_d C_d$ with $j=\lfloor K\rfloor<k$ eventually. Bounds (2) imply $|R_{0,j}-1|\le C_D$ by the first-U integral of $C_d-1$ using $j e^{-t}$ as the binomial mean and $\inf_D\Re a>-1$. From the rational product and the bounded-remainder gamma ratios one has $|(k/K)^aP_j|\le C_D$ and $|p_d|\le C_D k^{-\Re a}d^{\Re a-1}$. The exponential decay for $C_d$ bounds the normalized sum uniformly. Both stated domains are connected open sets containing the positive real axis. Normal families and the identity theorem now give locally uniform convergence with derivatives to the nonzero exponential in (1). For $\beta>0$ and on a physical cap $|1-u|\le M g/k^2$, $a$ stays bounded and $\Re a\ge-O_M(1/k)$; all such points lie in a fixed compact subset of $\Re a>-\beta/2$, proving the assertion. This argument gives no continuation beyond the stated parabola when $\beta=0$.
