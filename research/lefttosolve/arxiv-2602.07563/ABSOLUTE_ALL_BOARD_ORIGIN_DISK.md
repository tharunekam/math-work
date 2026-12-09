# One absolute physical zero-free disk for every board and rank

There exists an absolute $r_*>0$ such that for all integers $1\le k\le m,n$ the genuine minimum-matching transform on independent rate-one exponential costs satisfies
\[
                   \mathbb E\,e^{(mn/k)uC_{k,m,n}}\ne0
                   \quad\text{whenever }|u|\le r_* .
\]
The radius is independent of rank, both dimensions, and both surpluses. This is a mathematical proof of a fixed positive radius. Wästlund's Conjecture 11 requires the radius to be one.

## Closing both positive surpluses

If the assertion failed, there would be arbitrary boards with normalized zeros $u_j\to0$. At bounded ranks the [inverse-log theorem](FINITE_HORIZON_INVERSE_LOG_DISK.md) excludes such a sequence uniformly even at unbounded dimensions. Thus, passing to a subsequence, $k\to\infty$. The same theorem, oriented with the longer dimension as horizon, excludes any subsequence with $\max(m,n)\ge(1+\epsilon)k$ for fixed $\epsilon>0$. The exact [saturated origin theorem](FINITE_HORIZON_LOG_TRANSPORT.md) excludes both zero-surplus cases. We are left with strictly positive $g=m-k=o(k)$ and $n-k=o(k)$.

Take $J=\lfloor m/48\rfloor$, $b=k-J$ and $a=mu/k$. The [marked prefix theorem](UNIFORM_MARKED_PREFIX_CLUSTER.md) gives $E_J$ nonzero throughout $|y|\le1/3$ for the actual matching prices of this board. The last $b$ stages still use their actual variable prices. By the [exact conditional cutoff and convergent record expansion](late_flat_genuine_bounded_gap.md), their action on the incoming polynomial gives, up to nonzero factors,
\[
  \int_0^1 q^{\lambda g-1}(1-q)^{b-1}\, f(q)\,dq,\qquad
  \lambda=(1-a)^{-1}.
\]
Here $f=(1-aq)[E_J((a/(1-a))(1-q))/E_J(a/(1-a))]Z(q)/Z(0)$. The conditional factors and the prefix center are nonzero, and $f(0)=1$. The record expansion gives a sectorial analytic logarithm of $Z(q)/Z(0)$ bounded by $Ck|a||q|$ on $0<|q|<q_0,\ |\arg q|<\theta$ for absolute $q_0,\theta>0$. It also gives a bound $\exp(Ck|a|)$ for its modulus on the remaining real interval. In particular this controls complex cutoffs on either side of the positive axis. The endpoint term in the derivative vanishes because the last recorded event requires a distinct future birth. Its probability at the terminal cutoff is zero. This cancellation is required for the sector estimate.

For completeness, each root $\zeta$ of the incoming polynomial satisfies $|\zeta|>1/3$. Set $p=a/(1-a)$. Each prefix ratio factors as $1+p q/(\zeta-p)$. Thus all prefix factors have analytic logarithms on the sector, each bounded by $C|a||q|$; the product contains at most $J$ such terms. These estimates also give the global real-interval bound for this factor. Together with $1-aq$ the full multiplier $f$ has precisely the two hypotheses of [the beta transfer](CLOSING_SURPLUS_BETA_TRANSFER.md), with $\epsilon=|a|\to0$, $b\ge k/2$ eventually, $\lambda=1+O(\epsilon)$ and $g/b\to0$.

When $g$ stays bounded, the limiting rescaled cutoff integral is a positive gamma integral after passage to a constant integer subsequence. When $g\to\infty$, its complex phase has a unique nondegenerate saddle near the positive real value in the rescaled coordinate $q=(g/b)w$. The logarithm and tail bounds give a nonzero leading term with relative error tending to zero, by the cited beta transfer. Every subsequence of alleged zeros therefore leads to a contradiction. The trivial rank-one transform also satisfies the assertion. All the inputs above concern the actual physical matching transform, including the interaction of the variable-priced last stages with arbitrary prefix survivor counts.

## Consequences uniform over shapes

Using the absolute disk as $R$ in [the path cumulant and smoothing proof](UNIFORM_RECTANGULAR_NORMAL_APPROXIMATION.md) improves the uniform Kolmogorov bound to
\[
 \sup_{m,n\ge k}\sup_t
 \left|\mathbb P\left\{\frac{C_{k,m,n}-\mathbb E C_{k,m,n}}
                              {\sqrt{\operatorname{Var}C_{k,m,n}}}\le t\right\}
                   -\Phi(t)\right|\le C/\sqrt{k}
\]
for one absolute $C$. The normalized variance has the [two-sided scale bounds](UNIFORM_RECTANGULAR_VARIANCE.md) for all boards. The Gaussian moderate-deviation principle holds along **every** dimension sequence at every scale $b_k\to\infty$ with $b_k=o(\sqrt{k})$. The proof of the absolute disk is existential and the constant in these two consequences is also existential.

An independent [exact check of the first price perturbation](check_beta_first_correction.py) differentiates the physical first-event recursion and separately integrates the variable-price cutoff at suffix length two. It tests signed incoming Bernoulli representations, both signs of the flat price and six different positive surplus values. Its 552 comparisons verify the normalization and the interacting first derivative. They supplement the proof of the complete expansion and sector bounds.
