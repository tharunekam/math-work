# What a derivative at one point forces under exact prime toggles

Work with $L=-\log X$ and its law $\mu$ on $[0,\infty)$. A finite positive density of the totient-ratio distribution at $x\in(0,1)$ is equivalent, by the ordinary change of variables, to a finite positive density of $\mu$ at $t=-\log x$. Its value in the log coordinate is $xF'(x)$.

## Identities for the actual Euler product

For a prime $p$, set $w=\log(p/(p-1))$, $a=1-1/p$, $b=1/p$ and let $\nu$ be the law with this single prime omitted. For any Borel interval $J$,
$$
\mu(J)=a\nu(J)+b\nu(J-w).
$$
If $J$ is bounded above this gives a finite inverse,
$$
\nu(J)=\frac1a\sum_{j\ge0}(-b/a)^j\,\mu(J-jw).
$$
Iterate until the shifted interval lies below zero. This is valid also for $p=2$, when an infinite-series argument on the whole real line would require care. For any finite set $S$ of omitted primes, multiply the finite difference inverses and sum over nonnegative vectors $(j_p)_{p\in S}$ with $\sum j_pw_p\le\sup J$. Each resulting expression is nonnegative because it equals the omitted-prime probability. If the full law has derivatives at every point used by this inverse, the omitted-prime law has the corresponding signed linear combination as its derivative. One derivative does not provide all of these inputs.

There is also a positive neighbor inequality. Since $\mu(J+w)\ge b\nu(J)$ and $\mu(J-w)\ge a\nu(J-w)$,
$$
\mu(J)\le (a/b)\mu(J+w)+(b/a)\mu(J-w).
$$
For $J=[t,t+h]$, if the right derivative at $t$ is $D>0$, then the lower limit of the weighted sum of the two neighboring right slopes is at least $D$. At least one neighbor has strictly positive upper right density. The same holds on the left. When $t<w$, the lower neighbor contributes zero and the upper neighbor has a positive lower slope. These are statements about individual upper/lower densities or their weighted sum; they do not assert differentiability at either neighbor.

## Counterexample to finite-orbit propagation of differentiability

Fix any finite nonempty collection $S$ of primes and a distinguished $p\in S$. One can keep **every bit in $S$ independent with its exact probability and exact Euler shift**, keep the remaining log-ratio law singular, and have a positive two-sided derivative at $t>w_p$ while both $t-w_p$ and $t+w_p$ have oscillatory left and right slopes. This local model checks precisely the information supplied by finitely many toggles. The remaining law is synthetic.

Write $v_D=\sum_{q\in D}w_q$ and $c_D=\mathbb P(\{q\in S:B_q=1\}=D)$ for $D\subset S$. The $w_q$ are integer-linearly independent. In a putative product relation, the largest prime in the nonzero exponent vector cannot cancel against the other numerators or denominators; induction removes all exponents. Thus the only subset shifts equal to $0$ and to $w_p$ are the empty subset and $\{p\}$, and no subset shift equals $2w_p$.

Take a finite singular continuous measure $\sigma$ on a small interval around zero whose distribution has derivative one there. For instance, partition the positive side near zero at radii $1/n$ (rescaled inside the interval), give each resulting interval mass equal to its length, fill it with a scaled singular continuous measure, and reflect across zero. Because consecutive radii have ratio tending to one, the one-sided mass quotients both tend to one. Let $H$ consist of alternate symmetric annuli with radii $r_{k+1}=r_k^2$, starting from $0<r_0<1$ inside that support. The restrictions of $\sigma$ to $H$ and its complement separately have upper one-sided density one and lower one-sided density zero at the origin. The outermost annulus exhausts the ball up to an error $O(r_{k+1})$ along $r=r_k$.

Define the remaining log-ratio law $\nu$ locally near $t$ to be a translate of $\sigma|_H/c_\varnothing$, and locally near $t-w_p$ a translate of $\sigma|_{H^c}/c_{\{p\}}$, up to the same positive normalization. Take those neighborhoods small enough to avoid the other finitely many preimages $t+jw_p-v_D$, $j\in\{-1,0,1\}$. The preceding integer independence ensures there are no unaccounted coincidences. One can add a finite singular background of full support with zero density at this finite set of preimages, by weighting a singular full-support measure by the squared distance to the set capped at one, and then normalize. This does not affect the claims about positive or oscillatory slopes.

The product law is exactly $\mu=\sum_{D\subset S}c_D\,T_{v_D}\nu$. Near $t$ the two complementary pieces add back to a fixed positive multiple of $\sigma$, so the derivative exists and is positive. At $t+w_p$ only the $H$ piece contributes to first order. At $t-w_p$ only the complementary piece contributes to first order. Both neighboring distributions therefore have distinct upper and lower one-sided slopes. Applying $y\mapsto e^{-y}$ gives the same conclusions on the multiplicative orbit. The model can be chosen strictly increasing and singular on the interior.

This construction gives a counterexample to an implication from **any fixed finite subsystem**, not a counterexample to the totient problem. A single remaining law simultaneously factorizable by every other Euler Bernoulli prime is an additional infinitely many-prime restriction. The local neighborhoods in the finite model may shrink with $S$, so this example supplies no limiting Euler law.

## Simultaneous factorization and the endpoint

There is a precise way to state what the full family of these identities determines. Write $\mu_E$ for the actual law of $L$ and $\mu_N$ for the law of its prime sum through $N$. For a probability law $\lambda$ on $[0,\infty)$ the following are equivalent.

1. For every $N$ there is a probability law $\rho_N$ on $[0,\infty)$ with $\lambda=\mu_N*\rho_N$.
2. There is a probability law $\rho$ on $[0,\infty)$ with $\lambda=\mu_E*\rho$.

Indeed, nonnegativity gives $\rho_N((T,\infty))\le\lambda((T,\infty))$, uniformly in $N$. Pass to a weakly convergent subsequence, and use the almost sure convergence of the partial Euler sums. Laplace transforms show uniqueness of $\rho$ because the Laplace transform of $\mu_E$ is positive for every real $s\ge0$. Conversely, use $\rho$ convolved with the independent Euler tail. Thus the simultaneous shifts, including independence, allow an independent additive noise and no other change of law.

For example, independent rate-one exponential noise yields the continuous density $y\mapsto\int_{[0,y]}e^{-(y-s)}\,d\mu_E(s)$ on $(0,\infty)$. It is positive there since $0$ is in the support of $\mu_E$, and continuous since $\mu_E$ is atomless. This example retains all individual prime shifts but changes the global type and the endpoint behavior. In fact
$$
\rho(\{0\})\;\le\;
\frac{\lambda([0,h])}{\mu_E([0,h])}
\;\le\;\rho([0,h])
$$
for every $h>0$. Consequently matching the leading Euler small-ball normalization at zero forces $\rho=\delta_0$. This uses only the nonnegative support and independence. It does not require the explicit endpoint asymptotic.

On the original prime-bit probability space there is an even shorter uniqueness statement. Suppose a finite measurable statistic $H$ gains $w_p$ on changing the $p$ bit from zero to one, for each prime and almost every configuration of the other bits. The difference $H-L$ is invariant almost surely under every finite sequence of toggles. For each $N$, conditioning on the tail, this difference takes the same value at every prefix pattern, since every such pattern has positive conditional probability. It is therefore measurable with respect to the completed tail field, and Kolmogorov's zero-one law makes it constant almost surely. If its support has left endpoint zero, the constant is zero.

## Transport of marked tangent measures

Assume $\mu_E$ has derivative $d>0$ at $t$, fix finite $S$, and let $h_n\downarrow0$. Write $\mu_D^{\mathrm{mark}}$ for the subprobability obtained by requiring the selected subset of $S$ to equal $D$. Along a common subsequence, the rescaled subprobabilities $\mu_D^{\mathrm{mark}}(t+h_n\cdot)/h_n$ converge vaguely to $g_D(u)\,du$ for all $D\subset S$, where $0\le g_D$ and $\sum_D g_D=d$ almost everywhere. Indeed their sum converges vaguely to $d\,du$ by ordinary differentiability, giving local boundedness and domination of every component. No differentiability of the marked components is assumed.

For two subsets $D,E$, toggling the symmetric difference takes the first marked law to the second with position shift $v_E-v_D$ and mass multiplier $c_E/c_D$. Thus at the neighboring point $t+v_E-v_D$, the full rescaled measures along that same subsequence dominate a component converging vaguely to $(c_E/c_D)g_D(u)\,du$. Equivalently the lower limit of the full rescaled integral of each continuous compactly supported nonnegative test function dominates its integral against that density. Other components there can have unbounded mass. This transports actual parts of a tangent measure to the orbit without assuming a derivative at its neighbors. The finite-subsystem construction above explains why these transported parts cannot in general be promoted to whole derivatives.
