# An independent gamma factor for decreasing per-particle rewards

Let $m=k\ge1$ in the marked queue, normalize $a_k=1$, and take $0\le a_i\le1$. In stage $i$ each live particle earns cost per unit time $h_i=k a_i/i$. Suppose $h_1\ge\cdots\ge h_k=1$. This includes the proposed stronger shape restriction with $a_i$ nondecreasing, and all the genuine matching profiles with $m=k$. The argument does not require the extra monotonicity of $a_i$ itself.

The normalized marked cost $X$ admits the following decomposition in distribution:
$$
 X\ \stackrel{\rm law}=\ G+D,\qquad G\sim\operatorname{Gamma}(k,\mathrm{rate}\ 1),\quad G\perp D,\quad D\ge0 .
$$
In particular $R(u)=(1-u)^k E e^{uX}=E e^{uD}$ has nonnegative Taylor coefficients in the unit disk. The residual has zero atom
$$
 p=\Pr(D=0)=\prod_{j=1}^k\frac{j}{k a_j}.
$$
Its endpoint exponential moment (possibly infinite) is
$$
 L=E e^D=\prod_{i=1}^{k-1}\frac{k-i}{k(1-a_i)}.
$$
An early $a_i=1$ makes this product infinite. Empty products are one. The full open unit disk is zero-free whenever $L\le2$. The entire half-plane $\Re u<1$ is zero-free whenever $L\le2p$.

## Conditional construction and proof

Condition on the independent lengths of the finite stages, $T_i\sim\operatorname{Exp}(k-i)$, $1\le i<k$. The final stage is infinite. At its birth each particle receives an independent unit exponential lifetime. Write $E$ for this lifetime and measure time $t$ from that birth. For particle $j$ its reward is $E+H_j(E)$, where $H_j(t)=\int_0^t\eta_j(v)\,dv$ and $\eta_j(v)=h_i-1$ at time $v$ in stage $i$. The excess rate is nonnegative, nonincreasing and zero throughout the final stage. All these profiles are deterministic under the conditioning.

For each such profile, integration by parts first for $\Re u<1$ gives
$$
 (1-u)E[e^{u(E+H_j(E))}\mid (T_i)]
 =1+u\int_0^\infty\eta_j(t)e^{-t}e^{u(t+H_j(t))}\,dt.
$$
The boundary term at infinity vanishes since $H_j$ is bounded for fixed horizons. Invert the strictly increasing piecewise-linear map $x=t+H_j(t)$, and use its inverse $t_j(x)$ to define
$$
 q_j(x)=\frac{\eta_j(t_j(x))}{1+\eta_j(t_j(x))}e^{-t_j(x)},\qquad x\ge0.
$$
Taking right-continuous values at jumps, $q_j$ is nonnegative, nonincreasing, bounded by one and eventually zero. Thus it is the survival function on $[0,\infty)$ of a nonnegative variable $U_j$ with $\Pr(U_j=0\mid(T_i))=1-q_j(0)=1/h_j$. By the substitution, the preceding factor is $1+u\int_0^\infty e^{ux}q_j(x)\,dx$, exactly the conditional MGF of $U_j$. This construction explicitly includes any atoms at changes of the cost rate.

Given the same horizons, choose these $U_j$ independently and put $D=\sum_j U_j$. Choose $k$ fresh independent unit exponentials independently of everything else. For each particle its former conditional transform is the product of the transform of one fresh exponential and the conditional transform of $U_j$. Equality of Laplace transforms for real $u\le0$ identifies the full joint product law after averaging horizons. The sum of the fresh exponentials is $G$. The events $\{U_j=0\}$ are independent even unconditionally and independent of the horizon vector, since all their conditional success probabilities $1/h_j$ are deterministic. This proves the formula for $p$.

At real $u\uparrow1$, the single-particle integral tends to $1+\int\eta_j(t)e^{H_j(t)}dt=e^{H_j(\infty)}$. Monotone convergence, first in the conditional residual expectation and then over the horizons, gives
$$
 E e^D=E\exp\!\left(\sum_{j=1}^k H_j(\infty)\right)
 = E\exp\!\left(\sum_{i=1}^{k-1}(k a_i-i)T_i\right)=L.
$$
There have been $i$ potential births by stage $i$, which accounts for the factor $i$ in the middle sum. The exponential moment of $T_i$ is finite exactly when $k a_i-i<k-i$. All marked costs have finite exponential moments at real $u<1$ by the queue holding-factor bounds, so the transforms are holomorphic throughout $\Re u<1$.

For $|u|<1$, $|R(u)-1|\le E(e^{|u|D}-1)<L-1$ when $\Pr(D>0)>0$ and $L<\infty$. The inequality follows by the power series with nonnegative coefficients. Thus $L\le2$ suffices with an inclusive endpoint. If $D=0$ almost surely then $R=1$ directly. For $\Re u<1$, the comparison with its atom gives $|R(u)-p|\le E[e^{(\Re u)D};D>0]<L-p$ under the same nontriviality and finiteness conditions. Hence $L\le2p$ proves the half-plane.

For the genuine $m=k$ profile $a_i=ni/[k(n-k+i)]$ with $n>k$, these formulas specialize to $p=(n)_{\underline k}/n^k$ and $L=\prod_{i=1}^{k-1}(1+i/(n-k))$. At the minimal profile $a_i=i/k$, $D=0$. At the square profile with all $a_i=1$ and $k\ge2$, $L=\infty$. The factorization continues to hold in that case, while this endpoint-moment certificate leaves the full disk unresolved.
