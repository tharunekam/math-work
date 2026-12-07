# The genuine centre-averaged one-witness mass on the original time shelf

Let $G$ be the Schoenberg distribution of $R_n=\phi(n)/n$, and let $J$ be any positive-length interval with closure in $(0,1)$. Its endpoints may be included or excluded. At centre $x$ use squarefree labels $R_m>x$, $t=T_m=1/(R_m-x)$, $P^+(m)\le t$, and $V_j(m)=t(\log m/\log t)^j/[m(\log t)^2]$ for any fixed integer $j\ge0$. All time cuts here are on the genuine or explicitly matched modeled **terminal** time $Y<t\le Y^2$.

Let $\mathcal P$ be a Poisson point process on $(0,1]$ with intensity $du/u$ and $Z=\sum_{u\in\mathcal P}u$. Put
$$
 K(J)=e^\gamma\log2\int_J r\,dG(r).
$$
The integrated mass $\int_J\sum_{Y<t\le Y^2}V_j(m)\,dx$ tends to $K(J)\mathbb E Z^j$. For fixed $D>0$ and $0<\eta\le1$, let $E$ require that the genuine largest prime $p$ satisfies
$$
 0<p-Q_{m/p}\le p^{-D},\qquad P^+(m/p)<p^\eta,\qquad Q_n=R_n/(R_n-x).
$$
Then with $a=1/(D+2)$,
$$
 \lim_{Y\to\infty}\int_J \sum_{Y<t\le Y^2,\ E}V_j(m)\,dx
 =K(J)\frac{\eta a^{j+1}}{j+1}\mathbb E(1+\eta Z)^j .
 \tag{1}
$$
In particular the actual limiting zeroth-moment fraction is $\eta/(D+2)$. More generally insert a bounded height test $\psi(\log m/\log t)$, continuous except for a countable set. The right side becomes
$$
 K(J)\eta\int_0^a
     \mathbb E\!\left[(u(1+\eta Z))^j\psi(u(1+\eta Z))\right]du .
 \tag{2}
$$
For the unrestricted sum the corresponding expectation is $\mathbb E[Z^j\psi(Z)]$. The same limits remain true when the actual labels must satisfy $|\sigma_{-1}(\operatorname{odd}\phi(m))-(e^\gamma/2)(\log_3t+\gamma)|<\epsilon$ for any fixed $\epsilon>0$, by [additive-normal-order-for-the-odd-totient-in-the-reciprocal-pool.md](additive-normal-order-for-the-odd-totient-in-the-reciprocal-pool.md).

## Change of variable and joint prime process

For fixed $m$, write $x=R_m-1/t$. Fubini and $dx=dt/t^2$ convert the unrestricted integral exactly to
$$
 \int_Y^{Y^2}\frac{A(t)}{t(\log t)^2}
   \mathbb E_t\!\left[H_t^j\,1_{\{R_m-1/t\in J\}}\right]dt,\quad
 A(t)=\prod_{p\le t}(1+1/p),\quad H_t=\log m/\log t .
 \tag{3}
$$
The finite law $\mathbb P_t(m)=1/[mA(t)]$ chooses the primes independently with probabilities $q_p=1/(p+1)$. Mertens gives $A(t)\sim (e^\gamma/\zeta(2))\log t$. The input for the ordinary law is the classical independent model selecting $p$ with probability $1/p$, whose limiting random ratio has law $dG$. Its finite prefix has masses proportional to $1/\phi(m)$. Tilting that prefix by $R_m$ replaces $1/\phi(m)$ by $1/m$ exactly. The ordinary ratio product converges almost surely, since its expected sum of logarithmic losses is finite, and its mean tends to $\prod_p(1-1/p^2)=1/\zeta(2)$. Thus under $\mathbb P_t$, the limiting ratio $R_*$ has probability law $\zeta(2)r\,dG(r)$. Its distribution is atomless since $G$ is continuous.

Put $\mathcal P_t=\sum_{p\mid m}\delta_{\log p/\log t}$. For each compactly supported nonnegative continuous test $f$ on $(0,1]$, expand the logarithm of its Laplace functional:
$$
 \log\mathbb E_t e^{-\int f\,d\mathcal P_t}
 =\sum_{p\le t}q_p(e^{-f(\log p/\log t)}-1)+o(1)
 \longrightarrow\int_0^1(e^{-f(u)}-1)\,du/u .
$$
The quadratic errors vanish since on the support $p\ge t^\delta$ for fixed $\delta>0$. The remaining convergence follows from Mertens' reciprocal-prime asymptotic on $t^\alpha<p\le t^\beta$ for fixed $0<\alpha<\beta\le1$, then interval approximation. This proves the Poisson convergence on every compact subinterval away from zero. The expected discarded height from primes $p\le t^\delta$ is $O(\delta+1/\log t)$ by $\sum_{p\le z}\log p/p\ll\log(2z)$. The Poisson counterpart has mean $\delta$. Therefore $H_t$ converges jointly with the point process to $Z$. The two largest exponent locations also converge jointly: the limiting probability of fewer than two points in $[\delta,1]$ tends to zero as $\delta\downarrow0$. Any endpoint atom at $u=1$ has limiting probability zero.

The limit of $(\mathcal P_t,H_t)$ is independent of $R_*$. First approximate the ratio by its factors through an arbitrary fixed $M$. The expected omitted log loss is at most $\sum_{p>M}[-\log(1-1/p)]/p\to0$ uniformly in $t$. Those finite factors are independent of marks in $[t^\delta,t]$ for large $t$. First let $t\to\infty$, then $\delta\downarrow0$ and $M\to\infty$, using the height tail just proved. Uniform integrability of every fixed power follows from
$$
 \sup_{t\ge 3}\mathbb E_t e^{bH_t}<\infty\quad(b>0),
$$
since the log Euler product is bounded by $\sum_{p\le t}(p^{b/\log t}-1)/p\ll_b1$ using $\sum\log p/p\ll\log t$. The limiting moments are finite as well. Consequently the ratio indicator in (3), with its moving shift $1/t$, converges in weighted expectations for all endpoint conventions. The additive-normal-order restriction has probability $1-o(1)$; uniform integrability makes its omitted weighted expectation $o(1)$. All large-$t$ errors are uniform on $Y\le t\le Y^2$ by the definition of a limit at infinity.

The exact identity $p-Q_{m/p}=p/(1+R_m t/(p-1))$ holds on the genuine centre window. For primes $p\ge t^\delta$ and ratios with $R_m-1/t\in J$, the deep cut is equivalent up to an $O_{J,\delta,D}(1/\log t)$ endpoint displacement to $\log p/\log t\le a$. This follows by taking logs in $(p-1)(p^{D+1}-1)\le R_m t$. The power-separation test is exactly the second exponent $<\eta$ times the first. We use $P^+(1)=1$ and give $m=1$ no marked event. The exceptional event that the largest exponent is $<\delta$ has limiting probability $\delta$ and negligible effect as $\delta\downarrow0$ by uniform integrability.

The largest Poisson point $U$ is uniform on $(0,1)$ since $\Pr(U\le u)=\exp(-\int_u^1dv/v)=u$. Conditional on $U=u$ the lower points form the same process on $(0,u)$, equivalently $u\mathcal P'$ for an independent copy. This follows from independent increments, or from ordinary Poisson arrival times under $v=e^{-s}$. Thus the chance of no lower point in $(\eta u,u)$ is $\eta$; conditionally the sum of the points below $\eta u$ is $\eta uZ'$ with $Z'$ distributed as $Z$. The displayed boundary cuts have zero limiting probability. Since $Z=U(1+Z')$ has no atoms, the height tests in (2) have null discontinuity sets, also under the restricted event. Replacing the expectation in (3) by its limit and integrating $dt/(t\log t)$ proves (1),(2) and the unrestricted formula.

## Matching a genuine subintegral of the continuous last-prime model

Retain the actual ordered parents and replace their last prime by a real $q>P^+(n)$ with measure $dq/\log q$ and $R_{nq}=R_n(1-1/q)$. Use the same terminal $x=R_{nq}-1/t$, the same weight $t(\log(nq)/\log t)^j/[nq(\log t)^2]$, $q\le t$, $P^+(n)<q^\eta$, and the identical deep offset and height tests. This real integral has exactly the limit (2), without assigning an arithmetic totient to $q$.

In fact after Fubini the $q$-integration is against $dq/(q\log q)$, and the remaining parent sum over $P^+(n)<q^\eta$ supplies $A(q^\eta)$ times its harmonic probability law (the endpoint is immaterial to Lebesgue $q$). Put $q=t^u$, so the measure becomes $du/u$. At fixed $0<u\le1$, $A(q^\eta)/\log t\to(e^\gamma/\zeta(2))\eta u$; the joint ratio and total height converge to $(R_*,u(1+\eta Z))$ independently in the indicated factors. The boundary $u=a$ and countably many test discontinuities are null after integration in $u$. For $q\le t^\delta$ the normalized integral is $O_j(\delta+1/\log t)$ since $A(q^\eta)\ll\log(2q)$, the normalized parent height has uniformly bounded exponential moments, and $dq/(q\log q)$ is integrated only from 2. This justifies removing the origin and using dominated convergence elsewhere.

For any fixed $\delta_0>0$, impose also $h=\log(nq)/\log t>1+\delta_0$. The identity $e_n(q-Q_n)=nq/t=t^{h-1}$ gives the lower arithmetic cutoff $q-Q_n\ge a_x/[e_n\log(4nT_n)]$ uniformly for bounded positive $a_x$ at large times. The prior real-centre cutoff can always be chosen $\le1$ (indeed its separation inequality at $n=1$ bounds it by $(1-x)\log2$). The short upper cutoff $q-Q_n<T_n^{4/7}$ and enlarged parent order also hold: on $u$ in any fixed compact subinterval of $(0,a)$ the offset is $<1$, $T_n\asymp_J q$ and $P^+(n)<q\le Q_n+T_n$, with $T_n<t$. For the full deep range, sufficiently large $q$ gives these statements directly from $q-Q_n\le q^{-D}$ and the identities; bounded $q$ is negligible by the preceding integral bound or the discrete analogue. Thus the portion with this height cut is a matched subintegral of the earlier [registered signed comparison](../w28-net-signed-excess-after-smoothing.md), with the original terminal upper horizon imposed on this subintegral alone. The full registered $J(X)$ also includes terms outside that horizon. Its genuine and continuous centre-averaged $U=V_1+V_0/4$ portions have the same strictly positive limit from (2); positivity follows since the point process can contain arbitrarily many points in $(1/2,1)$. Their contribution to the averaged signed difference at coefficient $2.1$ is $-1.1$ times that limit. Averaging these two explicitly defined terms over all centres does not assume that the candidate-only signed inequality holds at every centre.

## What a finite positive derivative would force

Suppose $G'(x)=d>0$ is finite. First apply the above formula on $(x-\epsilon,x+\epsilon)$ and then let $\epsilon\downarrow0$ after dividing by $2\epsilon$. The zeroth-moment restricted limit is $xe^\gamma d\log2\cdot\eta/(D+2)$. These are iterated neighbourhood averages; they do not replace the actual count at that single centre.

There is an exact obstruction to interchanging those limits for height tests. The earlier sharp reciprocal-defect law, recorded in [real-successor-prime-excess.md](../real-successor-prime-excess.md), gives
$$
 B_x(v):=\sum_{T_0<T_m\le e^v,\ P^+(m)\le T_m}T_m/m
       \sim (xe^\gamma d/2)v^2 .
$$
Partial summation $\int_L^{2L}v^{-2}dB_x(v)$ yields true pointwise zeroth-moment shelf mass tending to $xe^\gamma d\log2$: the two boundary terms cancel to $o(1)$ and the integral contributes $xe^\gamma d\log2+o(1)$. The previous finite-upper-density separation gives $m(R_m-x)\log(2m)\gg_x1$, so for any fixed $0<s<1$ every sufficiently late label has $\log m/\log T_m>s$. Thus the pointwise mass on heights $>s$ has the same full limit. Its iterated neighbourhood average is $xe^\gamma d\log2\,\Pr(Z>s)$.

For $0\le s\le1$, $\Pr(Z\le s)=s\,\mathbb E[1/(1+Z)]=e^{-\gamma}s$. The first equality follows from $Z=U(1+Z')$ with $U$ uniform and independent. To evaluate the constant, compare its Laplace transform $\exp(\int_0^b(e^{-v}-1)dv/v)\sim e^{-\gamma}/b$ to the transform of its constant density on $[0,1]$; the contribution from $Z>1$ is $O(e^{-b})$. Hence the pointwise high-height surplus over that iterated average is exactly $xd\log2\cdot s$, tending to $xd\log2$ as $s\uparrow1$. Inside the one-witness deep sector the corresponding missing low-height averaged piece equals
$$
 xe^\gamma d\log2\,\eta\,\mathbb E\min\{a,s/(1+\eta Z)\},
$$
and is strictly positive, whereas its true pointwise mass at the hypothetical centre is eventually zero. These conclusions locate a necessary difference in the distribution of the genuine terminal weights. The signed inequality still requires control at the individual centre.
