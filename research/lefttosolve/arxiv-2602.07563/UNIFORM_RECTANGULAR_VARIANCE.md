# Two-sided variance on every matching rectangle

For the true normalized matching cost $Y=(mn/k)C_{k,m,n}$ on independent unit exponential entries, every feasible board satisfies
\[
                   k/8\le \operatorname{Var}Y\le196k .
\]
The lower estimate is the conditional-path inequality proved in [the normal approximation](UNIFORM_RECTANGULAR_NORMAL_APPROXIMATION.md). The following upper argument works through all positive surpluses and at exact saturation. It uses the untilted gap and age laws and does not require a variance asymptotic.

## Condition on the stage gaps

Use the [independent-clock construction](queue-occupation-transform.md). Stage $i\le k$ has horizon $E_i$ exponential of rate $\nu_i=m-i$ if this rate is positive. At $i=m=k$ it is infinite. Each birth $j\in[1,k]$ has an independent exponential lifetime $H_j$ of rate one. The normalized price per live particle in stage $i$ is $w_i=mn/[k(n-k+i)]$. It decreases, $iw_i\le m$, and the price after stage $k$ is zero. For $G_{jr}=\sum_{v=j}^r E_v$ the reward of label $j$ is
\[
 S_j=\sum_{r=j}^k (w_r-w_{r+1})\min(H_j,G_{jr}),\qquad Y=\sum_j S_j .
\]
This includes the infinite terminal gap by $\min(H_j,\infty)=H_j$.

Call $i\le m/2$ early. The reward accumulated at early stages is at most $\sum_{i\ge j,\ i\text{ early}}w_i E_i$; at all remaining stages the reward per unit time is at most two. The lifetime spent in those stages is at most $H_j$. Write $h_j=\sum_{r=j}^k1/r$. Minkowski's inequality and $\|\mathrm{Exp}(\nu_i)\|_2=\sqrt2/\nu_i$ give
\[
                         \|S_j\|_2\le 2\sqrt2(h_j+1).
\]
The conditional variance after fixing all finite gaps is a sum over the independent lifetimes. Hence its expectation is at most $\sum_j\|S_j\|_2^2\le40k$: interchange the sums to get $\sum h_j=k$ and $\sum h_j^2=2k-\sum_{j=1}^k1/j$.

## The variance of the conditional mean

Since $\mathbb E\min(H_j,t)=1-e^{-t}$, the conditional mean $M(E)=\mathbb E[Y\mid E]$ uses $1-e^{-G_{jr}}$ in the preceding sum. Its derivative in a finite gap is nonnegative and at most $w_i P_i$, where
\[
 P_i=\sum_{j=1}^i e^{-G_{j,i-1}},\qquad G_{i,i-1}=0.
\]
Indeed each differentiated term has $j\le i\le r$, and the price differences from $r=i$ onwards sum to $w_i$. Terms with an infinite terminal horizon contribute zero to the derivative. The bound $P_i$ is independent of the resampled gap $E_i$. Resampling that gap alone changes $M$ by at most $w_iP_i |E_i-E_i'|$. Efron–Stein gives
\[
                \operatorname{Var} M\le\sum_{i:\nu_i>0}
                             \frac{w_i^2}{\nu_i^2}\mathbb E P_i^2 .
\]
At an early stage $P_i\le i$ and $iw_i/\nu_i\le2$, so the early sum is at most $4k$.

For a late stage let $N_i$ be the number alive just after birth $i$, and $D_i=N_i-1$ the number of older survivors. As $P_i=\mathbb E[N_i\mid E]$, its second moment is at most that of $N_i$. Put $\nu=m-i\ge1$ and $J_\nu=\sum_{v=\nu+2}^m1/v$. An old label $j<i$ survives to this birth with probability $(\nu+1)/(m-j+1)$ by the product of the one-clock factors $\nu_s/(\nu_s+1)$. For $j<j'<i$, the analogous probability that both survive is
\[
 \frac{(\nu+1)(\nu+2)}{(m-j+1)(m-j'+2)}.
\]
This follows by using rate-one survival factors up to birth $j'$ and rate-two factors thereafter. Summing the joint probabilities yields
\[
 \mathbb E N_i^2=1+3\mathbb ED_i+\mathbb E[D_i(D_i-1)]
 \le1+3(\nu+1)J_\nu+(\nu+1)(\nu+2)J_\nu^2 .
\]
After division by $\nu^2$ this is at most $1/\nu^2+6J_\nu/\nu+6J_\nu^2$. Summing over $\nu=1,\ldots,m$ bounds the sum by $19m$, since $\sum J_\nu\le m$ and $\sum J_\nu^2\le2m$ by the harmonic-sum identities above. At late stages $w_i\le2$, and if a late stage exists then $m<2k$. The late part of the conditional-mean variance is consequently at most $152k$. Adding both parts and the conditional-lifetime variance proves the claimed $196k$ bound.

Together with uniform normal approximation, this identifies $\sqrt{k}$ as the normalized fluctuation scale uniformly over both board dimensions. No choice of aspect ratio is needed for the variance bounds.
