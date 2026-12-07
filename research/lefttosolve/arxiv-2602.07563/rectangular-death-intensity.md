# Explicit Poisson intensity of the tilted matching death count

In the [subquadratic full-disk proof](uniform-rectangle-poisson.md), write $\lambda=k^2/m$, $\theta=k/m$ and $Q_{k,d}=\binom kd q_{k,d}$, with $Q_{k,d}=0$ for $d>k$. For every fixed finite $A,M$,
\[
 \sup_{\lambda\le A,\ |u|<1,\ n\ge k}\;
 \sum_{d\ge0} M^d\left|Q_{k,d}
                -\frac{(kq_{k,1})^d}{d!}\right|\ \longrightarrow 0 .
\]
Indeed both coefficient sequences converge to the same coefficient on each extracted parameter subsequence, and the absolute differences times $M^d$ are bounded by $2(7AM)^d/d!$. This gives uniform convergence of the generating functions on every compact set of count parameters, and of all derivatives there.

For real $u\in(-1,1)$ the queue tilt by its actual exponential matching reward is a positive probability measure. Under that tilted measure the law of the total death count is $Q_{k,d}/\sum_eQ_{k,e}$. The normalization is at least one. The preceding convergence at $M=1$ and the corresponding convergence of the normalizations imply vanishing total variation distance to a Poisson variable of mean $kq_{k,1}$, uniformly in these boards and real prices. The same follows in exponentially weighted absolute distance for fixed $M$.

For sequences with $(\lambda,k/n,u)\to(\lambda_0,\xi,v)$ the limiting Poisson intensity is $\lambda_0 f(1)$. When $v\ne1$, put $x(s)=(1-\xi+(\xi-v)s)/(1-\xi+\xi s)$. The bounded solution of the first-order limiting equation gives an explicit integral
\[
 f(1)=1-\int_0^1\exp\left(-\int_t^1 \frac{ds}{s x(s)}\right)\,dt.
\]
To see it, integrate $f'+f/(s x)=1/x$ from $s=\epsilon$. The coefficient of the bounded initial datum is at most $\sqrt{\epsilon}$; the forcing is the integral of $s$ against the derivative of the integrating-factor ratio. Integrating by parts and sending $\epsilon$ to zero yields the formula. The singular cases at $v=1$ all give $f(1)=1$ by the endpoint arguments in the main proof.

The unpriced value is $f(1)=1/2$ in every aspect. If $\xi=1$ and $v\ne1$, then $x(s)=1-v$ and $f(1)=1/(2-v)$. If $\xi=0$ and $v\ne0,1$, the integrating-factor ratio is $t(1-v)/(1-vt)$, so $f(1)=1+(1-v)(\log(1-v)+v)/v^2$, using the logarithm continuous from $v=0$. Thus in the unpriced physical queue the death count converges to $\operatorname{Poisson}(\lambda_0/2)$ for every limiting short dimension.
