# The crossover to equal growing positive surpluses

Use the parameters of [the asymmetric edge limit](ASYMMETRIC_GROWING_SURPLUS_EDGE_LIMIT.md): $m=k+g$, $n=k+h$, $0\le h\le g$, $g\to\infty$, $g=o(k)$, $w_0=ng/(km)$, $\beta_k=h/(kw_0)$, $K=mw_0$, and $a=A/w$ with $w=w_0/(1+a/k)$, $A=n(1-u)$. Suppose $\beta_k\to1$; the dimensions may differ at every rank. Write
\[
       H_k=\int_0^{\log K} e^{-(1-\beta_k)t}dt,\qquad L=K/H_k.
\]
Then $(k/L)^a R_k(a)\to1$ locally uniformly on $\Re a>-1$ with all fixed derivatives. Here $R_k$ is the same normalized physical reverse value as in the asymmetric and [balanced](BALANCED_GROWING_SURPLUS_EDGE_LIMIT.md) theorems. When $(1-\beta_k)\log K\to0$ the scale $L$ is asymptotic to $K/\log K$; when $(1-\beta_k)\log K\to\infty$ it is asymptotic to $K(1-\beta_k)$. In either case and throughout the intermediate regime, for each fixed $M$ the full physical cap $|1-u|\le M g/k^2$, $|u|<1$, is eventually zero-free. Combined with the asymmetric theorem this holds for every growing sublinear-surplus sequence whose shorter-to-longer surplus ratio stays bounded below by a positive constant, by subsequence extraction.

Here are the details required to transfer the exactly balanced proof. In V-rate-one time the U rate is $r_k e+a$ until the population reaches $k$, with $r_k=\beta_k-(1-\beta_k)a/k$. For real $a>0$, at all sufficiently large $k$, $0<r_k\le1$ and $r_k\to1$. We have $H_k\to\infty$ because the integral over any fixed bounded interval tends to its length. When $d/L\to y\in(0,\infty)$,
\[
              H(d,r_k):=\int_0^{\log d}e^{-(1-r_k)t}dt\sim H_k.
\]
Indeed $|r_k-\beta_k|\log K=o(1)$, and from the integral defining $H_k$ the change from $\log K$ to $\log d$ costs at most $O(1+\log H_k)=o(H_k)$.

For the infinite real chain started at one, $M_k(t)=e^{-r_k t}(e_k(t)+a/r_k)$ is a martingale with terminal value $Z_k\sim\mathrm{Gamma}(1+a/r_k,1)$, by rescaling time in the balanced negative-binomial formula. Uniformly in $k$ large, $\mathbb E\sup_{t\ge T}|M_k(t)-Z_k|^2\le C_a e^{-r_k T}$. This follows from the martingale maximal inequality and its expected quadratic variation after $T$, which is $\int_T^\infty e^{-2r_k t}\mathbb E[r_k e_k(t)+a]dt=(1+a/r_k)e^{-r_k T}$. In particular $Z_k$ converges in law to $\mathrm{Gamma}(1+a,1)$.

Let $D_d(t)$ be the count of $d$ independent surviving V lifetimes of unit rate. Then
\[
        (dH_k)^{-1}\int_0^\infty e^{r_k t}D_d(t)dt\ \longrightarrow\ 1
              \quad\text{in probability}.                               \tag{1}
\]
Up to $\log d$ its normalized mean tends to one by the preceding comparison. A single V label's integral up to that time is bounded by $\min(e^V,d)$ since $r_k\le1$, and has second moment $O(d)$. Independence gives normalized variance $O(H_k^{-2})$. Between $\log d$ and $\log(dH_k)$ the additional mean per label is at most $\log H_k=o(H_k)$. The probability of any surviving label after the second endpoint is at most $1/H_k$. Inserting $e^{-r_k t}e_k(t)$ into the integral in (1) gives $Z_k+o_{\mathsf P}(1)$ after the same normalization. Truncate first on a fixed initial interval, whose weight is $O_{\mathsf P}(H_k^{-1})$ and on which the counts are tight. On the rest use the uniform martingale approximation and $\sup_{t\ge T}(a/r_k)e^{-r_k t}\to0$ uniformly. These estimates require no coupling of the gamma limits at different ranks.

The actual finite U count agrees with this infinite count until it reaches $k$. Truncating all clocks at $\log d+M$ leaves a surviving V with probability at most $e^{-M}$, and U saturation before that time has probability $O_{a,M}(d/k)=o(1)$ by the count mean and $r_k\le1$. The expected number of U hits on a still-live V up to that time is at most
\[
 C_a(d/k)\int_0^{\log d+M}e^{-(1-r_k)t}dt=O_{a,M}(dH_k/k)=o(1),
\]
using the independent uniform U removal order. Then let $M$ increase. Thus the post-first weight at $d/L\to y$ converges in expectation to $(1+y)^{-1-a}$ just as in the balanced theorem, since the killing coefficient is $(1+a/k)/K$ and $dH_k/K\to y$.

For a compact $D\subset\{\Re a>-1\}$ the real U comparison following the first expiry has rates $r'_k e+\Re a$, $r'_k=\Re r_k\to1$ uniformly. The rates are $\ge c_D e$, while $|\Im(r_k e+a)|\le C_D$ for $e\le k$. Hence the full count-path variation factor is uniformly bounded. Use the same capped occupation argument with $M_0=\sqrt K$, $T=(\log K)/4$ as in the balanced proof. Jensen's probability on this time interval is now proportional to $e^{-(1-r'_k)t}dt$. Its total unnormalized mass is comparable to $H_k$, since $|r'_k-\beta_k|\log K=o(1)$ and a decreasing positive integrand has at least one quarter of its integral on the first quarter of the interval. The negative binomial success parameter is $e^{-r'_k t}$ and its shape is $p_k=1+\Re a/r'_k$. The clipping correction has $M_0 e^{-r'_k T}\ge K^{1/8}$ for large $k$. The post-first decay is consequently $|R_{1,d}|\le C_D(1+d/L)^{-p_k}$ with $p_k-\Re a\ge1/2$ uniformly on $D$ eventually. For the difference estimate integrate the generator source through $\log K$, using mean count $O_D(e^{r'_k t})$; the resulting $O_D(d[1/K+1/(k-1)]H_k)$ and terminal residual $O_D(d/K)$ give $|R_{1,d}-1|\le C_D d/L$. The same two bounds apply to the first-U continuation $C_d$ exactly as in the balanced case.

The rational threshold weights still have the identical expressions $P_j=\prod_{l>j} l/(l+a)$ through $k$ and $p_d=a\Gamma(k+1)\Gamma(d+a)/[\Gamma(k+1+a)\Gamma(d+1)]$. On the positive axis, the normalized first-U sum is a Riemann sum with limit $a\int_0^\infty y^{a-1}(1+y)^{-1-a}dy=1$. For the far tail $d>ML$ use $p_k-\Re a\ge1/2$, which gives $O_D(M^{-1/2})$. The same summable margin and the difference bound at $j=\lfloor L\rfloor$ give local boundedness of the normalized complex functions on $D$. The normal-family argument and the translation to the physical $u$ window are unchanged. This proves the stated crossover and its physical conclusion.
