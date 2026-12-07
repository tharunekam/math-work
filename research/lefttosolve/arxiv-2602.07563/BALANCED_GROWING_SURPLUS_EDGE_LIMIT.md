# A log-normalized edge limit when equal positive surpluses diverge sublinearly

Suppose $m=n=k+g$ with $g\to\infty$ and $g/k\to0$. Write $w_0=g/k$, $A=n(1-u)$, $w=w_0-A/k$, $a=A/w$, and hence
\[
       w=w_0/(1+a/k),\qquad v=1+w,qquad
       1-u=\frac{g}{kn}\frac{a}{1+a/k} .
\]
Use the normalized physical reverse value $R_k=F/[H_0(v/w)^k]$ from [the closing-surplus cap](CLOSING_SURPLUS_FIRST_POLE_CAP.md), continued rationally in $a$. Put $K=m w_0$, $L=K/\log K$. Then
\[
                      (k/L)^a R_k(a)\ \longrightarrow\ 1                  \tag{1}
\]
locally uniformly for $\Re a>-1$, with convergence of every fixed derivative. The power uses the real logarithm of the positive ratio. In particular, for every fixed $M<\infty$, on every such sequence of boards the physical transform is eventually zero-free in
\[
                 |u|<1,\qquad |1-u|\le M g/k^2 .                         \tag{2}
\]
The limit is in the reverse normalization $H_0(v/w)^k$. The symmetric boundary product in the fixed-integer-surplus edge theorem uses different factors.

## A count process with equal V and per-capita U rates

In units in which V labels have rate one, the real positive $a$ reverse process is particularly simple. At $e<k$ expired U labels the next uniform U removal has rate $e+a$. A doubly live U removal contributes $w/v$, and the integrated killing rate is $ed(1+a/k)/K$, where $d$ is the number of doubly live labels. Indeed the original U rate $Be+A(1-e/k)$ has $B=w_0$ and consequently equals $w(e+a)$. Multiplication of the rational recursion by this time scale gives the same formulas for complex $a$. In particular all $d>0$ pivots $e+a+d+ed(1+a/k)/K$ have positive real part on a fixed compact subset of $\Re a>-1$ for all large $k$. Write $R_{e,d}$ for its normalized values with $R_{e,0}=1$ and $R_k=R_{0,k}$. When a U removal is first, its continuation from $d$ surviving V labels is
\[
       C_d=(1-d/k)R_{1,d}+(d/k)(w/v)R_{1,d-1},\qquad C_0=1 ,
\]
with a zero coefficient on an absent state at $d=k$.

Here are two uniform estimates for every compact set $D\subset\{\Re a>-1\}$, all $0\le d\le k-1$, and all sufficiently large $k$:
\[
  |R_{1,d}|\le C_D(1+d/L)^{-(1+\Re a)},\qquad
  |R_{1,d}-1|\le C_D d/L.                                                \tag{3}
\]
They also hold with $C_d$ on the left through $d=k$, with the first one unchanged in form. The replacement follows by $d-1\ge d/2$ for $d\ge2$, $|w/v|\le1$, and $d/k\le C d/L$ in the difference estimate.

To verify (3), after the first U expiry use real U rates $e+\Re a$ and independent real V clocks. Through every time horizon the absolute complex U path measure costs at most
\[
        \prod_{e\ge1}\sqrt{1+(\Im a)^2/(e+\Re a)^2}\le C_D,
\]
since each count is visited at most once, and the survival rates have identical real parts. This applies also after fixing all V clocks, hence up to their last expiry. Complex penalties have modulus at most one, and $|w/v|=O_D(g/k)$. In particular every continuation at $e\ge1$ is bounded by $C_D$.

For the decay estimate set $T=(\log K)/4$ and $M_0=\sqrt K\le k$ eventually. Let $\hat e=\min(e,M_0)$. On a realized path, capped penalty through time $T$ for any initially doubly live label costs at most $CM_0 T/K=o(1)$. A U removal mark pays for its label's entire omitted capped penalty, since $|w/v|\le1/2$ eventually. Conditional on the real U process the independent V clocks therefore bound the absolute expectation, up to $C_D$, by
\[
        \exp\left[-c(d/K)\int_0^T \hat e(t)e^{-t}dt\right].
\]
Indeed each label incurs the capped penalty up to $\min(T,V_i)$ and $1-e^{-x}\ge c x$ for the allowed cost $x\le1$. A real count started at one is the pure birth chain of rates $e+\Re a$, stopped at $k$. Before stopping, $e(t)=1+N_t$ with $N_t$ negative binomial of shape $p=1+\Re a$ and success parameter $h=e^{-t}$. For all $s\ge0$, uniformly for $a\in D$,
\[
       \mathbb E e^{-sh(1+N_t)}
       =e^{-sh}[h/(1-(1-h)e^{-sh})]^p\le C_D(1+s)^{-p}.
\]
For $h\ge1/2$ use the leading exponential. For $h<1/2$ and $sh\le1$ the bracket denominator is at least $h(1+s/4)$. For $h<1/2$ and $sh>1$ the denominator is bounded away from zero and $h^p e^{-sh}\le C_D s^{-p}$. Clipping the unstopped count to $M_0$ adds at most $e^{-s M_0h}$ to this upper bound. This accounts for stopping at $k$ as well, and $M_0h\ge K^{1/4}$ through $T$. Jensen's inequality using the uniform probability $dt/T$ inside the preceding exponential now gives the first bound of (3), with $s=cdT/K$. Retaining the actual exponent $p=1+\Re a$ is needed on compact sets with large positive real part.

For the difference estimate apply the generator to the constant one over the time window $T'=\log K$. Its value is $-ed(1+a/k)/K-(e+a)(d/(k-e))(1-w/v)$, defined as zero at $d=0$. Under the real U comparison started at one, $\mathbb E e(t)\le C_D e^t$. Given the current U count, uniform labels and independent V clocks give expected doubly live count $d_0(k-e(t))e^{-t}/(k-1)$, starting at $d_0$. Thus the Duhamel integral through $T'$ has modulus at most $C_D d_0(1/K+1/(k-1))\log K\le C_Dd_0/L$. At $T'$ the continuation differs from one only if some initial V remains, with probability at most $d_0/K$ and a bounded continuation by the path comparison. This proves the second bound.

## The real first-expiry limit at the characteristic V count

Fix real $a>0$ and a sequence $d/L\to y\in(0,\infty)$. Start after the first U at $(1,d)$. For an unstopped U chain of rates $e+a$ the positive martingale $e^{-t}(e(t)+a)$ is bounded in $L^2$. For example, the negative-binomial formula above gives the uniform second moment and its limiting Laplace transform $(1+s)^{-(1+a)}$. Hence $e^{-t}e(t)\to Z$ almost surely with $Z\sim\operatorname{Gamma}(1+a,1)$ in shape-rate convention. Couple the physical U count to this infinite process until the first time the count reaches $k$.

Let $D_d(t)$ count the $d$ independent V lifetimes exceeding $t$. With probability tending to one, there is no U-induced removal of one of these labels while its V clock is alive, and the U count does not reach $k$ before their last expiry. To see this, truncate at $T_d=\log d+M$ for fixed positive $M$. After this time the probability of a surviving V label is at most $e^{-M}$. Before $T_d$ the probability of reaching $k$ is $O_{a,M}(d/k)=o(1)$ by the first count moment. For each U jump before $T_d$ in the stopped process the label chosen is uniform among the original $k-1$ remaining labels marginally given its jump time and index, by an independent random permutation. Its probability of hitting an initially live V label whose clock survives that time $t$ is $d e^{-t}/(k-1)$. The expected total number of such hits is at most $C_a d T_d/k=o(1)$, since the jump intensity has mean at most $C_a e^t$ before stopping and $d\log d/k=O(K/k)=o(1)$. Let $M$ increase after the rank limit. Thus the post-first path weight, except on an event of probability tending to zero, is
\[
                \exp[-(1+a/k)K^{-1}\int_0^\infty e(t)D_d(t)dt] ,
\]
using the unstopped U count in this display. Both the true and comparison weights lie in $[0,1]$ at real positive $a$ for all sufficiently large $k$.

The Pareto tail of $e^{V_i}$ gives the elementary weak law
\[
   \frac1{d\log d}\int_0^\infty e^tD_d(t)dt
        =\frac1{d\log d}\sum_{i=1}^d (e^{V_i}-1)
        \ \xrightarrow{\mathsf P}\ 1.                                  \tag{4}
\]
Indeed the summands before subtraction have tail $1/x$ for $x\ge1$. Truncating them at $d$ gives a mean $\log d+O(1)$ and variance $O(d)$. The additional part up to $d\log d$ costs $O(\log\log d)$ per mean, and a term beyond $d\log d$ has union probability at most $1/\log d$. The same weighted integral with the factor $e^{-t}e(t)$ tends in probability to $Z$ after that normalization. On each fixed initial time interval the normalized contribution tends to zero; after a large fixed time, almost sure convergence of $e^{-t}e(t)$ makes its supremum difference from $Z$ small in probability, and (4) controls the total mass. Since $d\log d/K\to y$, bounded convergence in distribution gives
\[
                R_{1,d}\longrightarrow\mathbb E e^{-yZ}=(1+y)^{-1-a}.
                                                                            \tag{5}
\]
Also $C_d$ has this limit since $d/k\to0$. As (5) holds along every sequence $d/L\to y>0$, the convergence is uniform on compact subintervals of positive $y$.

## Beta summation and holomorphic continuation of the limit

If no U event occurs before the number of surviving V labels first reaches $j$ from $k$, the mass is $P_j=\prod_{h=j+1}^{k}h/(a+h)$. At the first U event with $d\ge1$ still surviving, the unconditional mass is
\[
        p_d=a\frac{\Gamma(k+1)\Gamma(d+a)}{\Gamma(k+1+a)\Gamma(d+1)}.
\]
Both identities follow by the exponential race between the first U expiry and the V deaths (or a beta integral). In particular $R_k=P_0+\sum_{d=1}^k p_d C_d$ for real $a>0$. At this real $a$, $(k/L)^a P_0\to0$, and uniformly for $d/L$ in compact positive intervals $(k/L)^a p_d=[a/L](d/L)^{a-1}(1+o(1))$ by the Gamma ratio asymptotic. The small-$d$ tail up to $\delta L$ is $O_a(\delta^a)$ and the tail above $ML$ is $O_a(1/M)$, using (3) and the uniform bounds $p_d\le C_a k^{-a}d^{a-1}$. Equations (4)–(5) and Riemann convergence therefore yield
\[
       \lim (k/L)^aR_k=a\int_0^\infty y^{a-1}(1+y)^{-1-a}dy=1 .
\]

For local normality throughout $\Re a>-1$, choose $j=\lfloor L\rfloor$ and use the exact $R_k=P_j R_{0,j}+\sum_{d>j}p_d C_d$. Uniformly on any compact $D$ in this half-plane, $|(k/L)^aP_j|\le C_D$ and $|p_d|\le C_D k^{-\Re a}d^{\Re a-1}$ by bounded-remainder gamma ratios or products of the rational factors. The first-U formula applied to $R_{0,j}-1$ subtracts the constant-one expectation: it integrates $a e^{-at}(C_d-1)$ with the binomial V count at time $t$. The real V laws have mean $j e^{-t}$, so the difference bound of (3) gives $|R_{0,j}-1|\le C_D j/L$ because $1+\inf_D\Re a>0$. The formula continues to negative real parts by these integrable differences, or directly by the rational first-event recurrence. The second sum after normalization has modulus at most
\[
 C_D\sum_{d>j}d^{-1}(d/L)^{\Re a}(1+d/L)^{-1-\Re a}\le C'_D.
\]
Thus the normalized physical functions are locally bounded and holomorphic there for all sufficiently large ranks. The positive real limit and the identity theorem imply locally uniform convergence to one by the normal-family argument, establishing (1). For a physical mark in (2), $|a|$ is bounded in terms of $M$ and $\Re a\ge-O_M(1/k)$ because $\Re(1-u)\ge0$ and $a=A/w_0+O_M(1/k)$. These points lie in a common compact subset of the asserted half-plane. The reference factors are nonzero at physical regular marks, proving (2).
