# An explicit constant for the three-halves dimension bound

For integer $m,n\ge k\ge2$, the full matching disk is zero-free if $\max(m,n)\ge18000\,k^{3/2}$. The [factorial moment proof](uniform-three-halves-rectangle.md) applies with the energy constant $C_1=8000$ and the radius increment constant $M=2500$. Here are the uniform numerical bounds.

For $\beta\le1/2$, $\Re H_j>0.48$, $\Delta h_j\le2/k$, and the total variation of $H_j$ is at most $5$. In fact $U'(j)=(1-1/m)/(1-j/m)^2<2$; $V'(j)\le 2[(1-\theta)^{-1}+\theta(1-\theta)^{-2}]<3$, since the other factor $j(j-1)/(j+n-k)$ has derivative at most one and value at most $k$. Both increments increase. Thus $\|p\|_\infty<5/k$ and the total variation of $p$ is at most $[2/0.48+10/(0.48)^2]/k<48/k$. The derivative estimate in the [increment argument](uniform-log-rectangle.md) gives $\max |s_j|\le 53/k$ (and $s_1=h_1<2/k$). Summation bounds $|r_j|/j$ by the same quantity.

For $\beta\ge1/2$ and $j\le k/2$, $1+\Re G_j\ge j/4$, giving $|s_j|\le (1-1/(3j))|s_{j-1}|+8/(jk)$ and hence $|s_j|\le24/k$. For $j>k/2$, $j\ge2$ implies $j-1\ge k/4$ (also at $k=2,3$). The forcing is at most $16/[k(1+k-j)]$. The resulting late bound is
\[
 |s_j|\le (40/k)[1+\log(k/(k-j+1))].
\]
At all stages $|r_j|/j\le 24/k$, from the early estimate and the late $|r_j|\le7$. Consequently the energy is at most $(1600/k)\int_0^1(1+\log(1/x))^2dx=8000/k$. This also dominates the low-$\beta$ estimate.

Now take $M=2500$ in the factorial moment induction, so $\eta\le1/50$. The translation remainder and preceding estimates still apply. For $g\ge1/2$, the three positive terms in inequality (5), divided by $g$, are at most $148/2500+18/50+17\sqrt{2}/50<1$. For $g<1/2$, $17\eta\sqrt g\le g/2+145\eta^2$ and $18\eta\le0.36$, leaving a nonnegative gap and a budget of at least $1250\eta^2$ for the combined $219\eta^2$. Thus (4) holds with this $M$. Finally $4\sqrt{2500\cdot8000}<18000$, which implies $2\lambda b_k<1/2$ under the displayed dimension condition; it also ensures $\theta\le1/30$.
