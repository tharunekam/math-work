# Sharp angular summability criterion

In the notation and with the constant $C$ of [the independent angular estimate](ANGULAR_BLASCHKE_ENDPOINT.md), let $h:[0,1]\to[0,\infty)$ be continuous and nondecreasing with $h(0)=0$. Every positive probability law on $[0,\infty)$ with atom $p>0$ at zero satisfies
$$
  \sum_{\Re\xi>0}\theta(\xi)h(\theta(\xi))
  \le C\log(1/p)\left[\log(4)h(1)
                    +\int_0^1h(t)\frac{dt}{t}\right].
$$
Indeed, if $A(t)=\sum_{\theta\ge t}\theta$, the left side is $\int_0^1 A(t)\,dh(t)$. The truncated first-moment bound gives $A(t)\le C\log(1/p)\log(4/t)$. Tonelli and $\log(1/t)=\int_t^1 ds/s$ give the displayed expression. The power family and $h(t)=(1+\log(1/t))^{-1-\varepsilon}$ are examples.

If the integral diverges, the two-atom transform $1/4+(3/4)e^{-z}$ has an infinite weighted sum. For its upper-half-plane zeros, $\theta_j\ge c/(j+1)$ for a fixed $0<c<1$. Monotonicity and the integral test then bound its sum below by a positive constant times $\int_0^c h(t)dt/t$. The same obstruction to a *uniform* estimate holds among rational finite positive holding mixtures. The transforms $1/4+(3/4)(1+z/N)^{-N}$ have the same atom, and each fixed finite collection of these two-atom zeros is the limit of distinct explicit zeros of these rational transforms. Continuity of $h$ transfers arbitrarily large finite partial sums. Thus the Dini integral characterizes exactly the uniform guarantees for this class of angular gauges.

For the true tilted square law the factor $\log(1/p)$ is $O(k)$, so every such Dini gauge gives a uniform linear bound in rank. The necessity example concerns generic positive laws and mixtures.
