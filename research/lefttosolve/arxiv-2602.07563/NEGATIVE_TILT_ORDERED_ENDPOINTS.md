# Terminal ordered gaps at a negative physical matching tilt

Let $b=n-k\ge0$, $m>k$, $\tau=k/m$, and put the physical tilt at $z=-mB$. The times below are the ordered reverse ages in the physical integral for $F_{k,m,n}(z)$. The real tilted integral, normalized to mass one, defines their probability law. Let $G_s$ be the gap during which $s$ labels survive and $T_j=\sum_{s=j}^kG_s$ the time when the number of survivors drops from $j$ to $j-1$.

Fix $c_0>0$ and $0<B_*\le1$. Uniformly when $\tau\le1-c_0$, $0\le b\le k$ and $B_*\le B\le1$,
\[
 \max_{1\le j\le k}\left|T_j-\sum_{s=j}^k\frac1{b+(1+B)s}\right|=O_{\mathsf P}(1).                 \tag{1}
\]
Here uniform tightness means the supremum of the probabilities above a fixed threshold tends to zero as that threshold grows. At $b=0$ the maximum age is $(1+B)^{-1}\log k+O_{\mathsf P}(1)$.

If $J=J_k\le k$ satisfies
\[
       J\left(\frac{b+J}{b+k}\right)^{1/(1+B)}\longrightarrow0,             \tag{2}
\]
the total variation distance of $(G_1,\ldots,G_J)$ from the product of independent exponentials of rates $b+(1+B)s$, $1\le s\le J$, tends to zero. The assertion holds along any sequence satisfying the displayed bounds. In particular $J=o(k^{1/3})$ works at exact saturation throughout $B_*\le B\le1$. Each fixed $J$ works for any $b=o(k)$. This identifies an increasing portion of the endpoint distribution under the physical real tilt. It does not establish nonvanishing of the complex transform.

## A positive finite mixture, including $b=0$

In the reverse integral use the original times $t$ and define $X(t)=(b+s(t))/m$, $A(t)=Bt+\int_0^t X(v)dv$ and $K(t)=1+\int_0^t X(v)e^{A(v)}dv$, where $s(t)$ is the number of unexpired labels. Apart from a positive mark-independent factor, the normalized density before integration on the ordered cone is proportional to
\[
  e^{-bT_1-(1+B)\sum_j T_j}\prod_{j=1}^k K(T_j).                    \tag{3}
\]
For completeness, in [the reverse ordered representation](REVERSE_COUNT_PROCESS.md) the density of the ordered $U$ times has the exponential $\exp[-b\max U-(1-v)\sum U]$ with $v=z/m$. Dividing by its normalizing reciprocal factors in $H_k$ leaves the order-cone constant $\prod_{s=1}^k(b+s)(1-s/m)$. At small positive $v$ the independent $V$ integration for a site $t$ gives $e^{-vt+\int_0^tX}+v\int_0^t e^{-vx+\int_0^x X}dx$. Integration by parts gives $1+\int_0^t X(x)e^{-vx+\int_0^xX}dx$. Continue to $v=-B$ at the level of the finite rational ordered integral. Indeed expand the site factors in exponentials in each gap as below. Each resulting positive-real denominator on $B\ge0$ is $b+s(1+B)-N_s(B+X_s)$ with $0\le N_s\le s$; each is at least $(b+s)(1-s/m)>0$. This proves (3) for $b=0$ as well. In this paragraph the unnormalized density is the integrand for $F$; normalization to a probability divides it by its total integral.

Write $X_s=(b+s)/m$ and $d_s=X_s/(B+X_s)$. As time increases, the piecewise constant function $d_s$ decreases. From $K=1+\int d_s\,d(e^A)$ one obtains for the site exiting at $T_j$ the exact expansion
\[
 K(T_j)=(1-d_k)+\sum_{a=j+1}^k (d_a-d_{a-1})e^{A(T_a)}+d_j e^{A(T_j)}.       \tag{4}
\]
All coefficients are nonnegative and sum to one. Choose independently for each site $j$, given the gaps, a mark $L_j\in\{0,T_k,\ldots,T_j\}$ with probabilities proportional to its summands in (4). Let $N_s$ count the marks at or beyond $T_s$. Such marks can only come from sites $j\le s$, hence $0\le N_s\le s$. Given the discrete mark indices, the gaps are independent exponentials with rates
\[
 R_s=b+(1+B)s-N_s(B+X_s),\qquad
 (b+s)(1-s/m)\le R_s\le D_s:=b+(1+B)s .                              \tag{5}
\]
This follows by expanding (3) and collecting the exponent of $G_s$. Under this joint coupling $E_s=R_sG_s$ are iid standard exponentials, jointly independent of the array of discrete mark indices. Conversely, conditional on the gaps, the marks are independent. Both conditionings use precisely the same joint measure.

## First domination and a strict improvement

Below, constants can depend on $B_*$ and $c_0$. Denote $u_j=(b+k)/(b+j)\ge1$. Equation (5) gives
\[
 T_j\le\sum_{s=j}^k\frac{E_s}{b+s}+\sum_{s=1}^k\frac{E_s}{m-s},
\]
since $1/[(b+s)(1-s/m)]-1/(b+s)=s/[(b+s)(m-s)]$. The second sum has bounded mean. The centered reverse partial sums of the first sum have a tight maximum by the $L^2$ maximal inequality, since $\sum_{s\ge1}s^{-2}<\infty$. Their means differ from $\log u_j$ by a bounded amount by integral comparison. Thus for every $\epsilon>0$ one may choose $C$ so that with probability $1-\epsilon$ all $T_j\le\log u_j+C$. On the same event
\[
 A(T_j)=BT_j+(b/m)T_j+m^{-1}\sum_i\min(T_i,T_j)\le B\log u_j+C'
\]
for a constant $C'$ depending on $C$. Indeed $k^{-1}\sum_i\log u_i\le k^{-1}\sum_i\log(k/i)\le1$ and $(b/m)\log u_1$ is uniformly bounded, using $x\log(1+1/x)\le1$ for $x>0$. We shall call an event determined only by the times *good* when it satisfies these deterministic bounds, and adjust the constant after each use.

Fix a gap $s$ and $j\le s$. Before the factors $e^A$ in (4), the total coefficient for $L_j\ge T_s$ is $d_s$ by telescoping. Its weighted mass is at most $d_s e^{A(T_j)}$ because $A$ is increasing. The mass of earlier marks is at least $1-d_s$. The uniform bounds
\[
 d_s\le C_1\frac{b+s}{b+k},\qquad 1-d_s\ge c_1>0
\]
follow from $B\ge B_*$ and $(b+k)/m\le2$. For $s/2\le j\le s$ the late mass on the good event is bounded by $C_2[(b+s)/(b+k)]u_j^B\le2C_2$, since $0<B\le1$ and $(b+s)/(b+j)\le2$. Consequently every such label has conditional probability at least $p>0$ to mark strictly before $T_s$. The constant $p$ can depend on the chosen good event. There are at least $s/2$ such labels and they are conditionally independent. The elementary Bernoulli Chernoff bound implies, with $\delta=p/4$,
\[
 \Pr(N_s>(1-\delta)s\mid (G_a))\le e^{-p s/16}
\]
on the good event. Choose $S$ sufficiently large so the sum of the bounds for $s\ge S$ is below $\epsilon$. Except on an event of probability at most $2\epsilon$, $N_s\le(1-\delta)s$ simultaneously for all $s\ge S$.

Set $\gamma=\delta B_*/2$. For $s\ge S$ and $b+s\le\gamma m$, (5) now yields $R_s\ge b+(1+\gamma)s$, by using $X_s\le\gamma$. The excluded gaps cost a tight additive error. For $s<S$ their sum is bounded by $c_0^{-1}\sum_{s<S} E_s/s$. For $b+s>\gamma m$, their total is bounded by $(c_0\gamma m)^{-1}\sum_{s=1}^k E_s$, with bounded expectation. The remaining gaps contribute at most $\sum_{s=j}^k E_s/[b+(1+\gamma)s]$. By the same maximal inequality and integral comparison as above, this is at most $q\log u_j+O_{\mathsf P}(1)$, uniformly in $j$, for $q=1/(1+\gamma)<1$. The integral comparison uses $|(\log[(b/(1+\gamma)+k)/(b/(1+\gamma)+j)])-\log u_j|\le \log(1+\gamma)$. These bounds hold without conditioning the $E_s$ on the good event; probability bounds on the unrestricted sums suffice by intersection. We have proved that for any requested exceptional probability there are $q<1$ and $C_3$ so that the time-only event $T_j\le q\log u_j+C_3$ for all $j$ exceeds the requested probability of success. On this event $A(T_j)\le Bq\log u_j+C_4$ by the same mean bound as before.

## Optimal logarithmic coefficient and the terminal law

On the improved time-only event, $K(T_j)\ge1$ and the conditional late probability is at most $C[(b+s)/(b+k)]u_j^q$. Summing over $j\le s$ gives
\[
 \mathbb E[N_s\mid (G_a)]\le C' s\left(\frac{b+s}{b+k}\right)^{1-q}.                \tag{6}
\]
Indeed $(b+j)/(b+s)\ge j/s$ and $\sum_{j=1}^s(s/j)^q\le s/(1-q)$. It follows that $H=\sum_s N_s/(b+s)^2$ is uniformly tight. On the time-only good event its conditional mean is bounded by a constant times $(b+k)^{q-1}\sum_s(b+s)^{-q}$, which is bounded by decreasing integral comparison, uniformly even when $b=0$. Conditional Markov and the adjustable exceptional probability prove tightness. Since the $E_s$ are independent of the marks, conditioning in the reverse direction and using Markov again proves that $\sum_s E_sN_s/(b+s)^2$ is tight too. Equation (5) now gives
\[
 0\le\sum_{s=j}^k G_s-\sum_{s=j}^k E_s/D_s
 \le C\sum_{s=1}^k E_sN_s/(b+s)^2
\]
for every $j$. Another centered reverse-sum maximal inequality proves (1).

The deterministic sum in (1) is at most $(1+B)^{-1}\log u_j+C$ by the preceding integral comparison. Thus, with arbitrarily large probability, the times satisfy $A(T_j)\le[B/(1+B)]\log u_j+C$ simultaneously. Apply (6) again with exponent $q=B/(1+B)\le1/2$. Its constant now depends on the requested exceptional probability and the fixed shape and mark bounds, uniformly in $B$. For $s=J$, (2) implies $\Pr(N_J>0)\to0$ by conditional Markov followed by letting the exceptional probability decrease to zero. For $s\le J$ any mark at or beyond $T_s$ is also at or beyond $T_J$, giving $N_s\le N_J$. Therefore on $\{N_J=0\}$ all terminal gaps equal $E_s/D_s$ for $s\le J$. The latter form an independent product law without conditioning, so the coupling inequality bounds the total variation distance by $\Pr(N_J>0)$.

## An obstruction to uniform pointwise continuation

Consider an exact saturated board and the empirical times $(0,\ldots,0,t)$. For its last site $X=1/m$ and $K(t)=[B+m^{-1}e^{(B+1/m)t}]/(B+1/m)$. Fix real $B_0>0$. For large $m$ choose $t=t_m>0$ to solve $e^{(B_0+1/m)t}=m\sqrt{B_0^2+y^2}$ and $yt=\pi+\arg(B_0+iy)$ for $y>0$. More explicitly set $t=\log(m\sqrt{B_0^2+y^2})/(B_0+1/m)$. Then $yt-\arg(B_0+iy)$ is zero at $y=0$ and exceeds $\pi$ for $y=2\pi B_0/\log m$ when $m$ is sufficiently large. The intermediate value theorem gives a solution with $y=O(1/\log m)$ and $K_{B_0+iy}(t)=0$. The repeated zero times may be approached inside the ordered cone. Thus a lower bound on the complex site modulus, uniform over every empirical time vector and a fixed disk, fails even for $B_0=1$. The probabilistic endpoint result controls atypical real configurations; a proof of complex nonvanishing still needs the physical complex bulk saddle and relative errors on its scale.

The same coupling gives total variation convergence *jointly with the bulk*. The normalized terminal exponentials $(E_s/D_s)_{s\le J}$ are independent of the mark indices and of $(E_s)_{s>J}$, hence of the actual bulk gaps. Replacing the terminal vector by this independent vector and leaving the bulk unchanged changes the full vector with probability at most $\Pr(N_J>0)$. The checker `check_negative_ordered_endpoints.py` replays (3)–(5) against the physical queue using exact fractions. All 320 cases passed, including $b=0$ and marks above one.
