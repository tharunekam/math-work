# A growing zero-free disk for square perfect matching

**Theorem.** For all sufficiently large integers $n$, the transform $F_{n,n,n}(t)$ has no zeros when $|t|\le 0.1\sqrt{n\log n}$. More generally the argument gives each fixed constant $c<1/\sqrt{27}$ in place of $0.1$. This is an asymptotic partial result toward the conjectured radius $n$.

The proof combines the queue and prefix identities from the companion papers with a quantitative comparison of complex transforms. The Gaussian limit itself is prior work; the Lund seminar cited below describes both an exact sampler and a Gaussian limit for the exponential square model.

## An iid integral and its linear part

Take iid pairs $(A_l,E_l)$, $l=1,\ldots,n$, of independent rate-one exponential variables, representing arrival times and service lifetimes. Write
$$
 X_t=\sum_l 1_{\{A_l\le t\}},\qquad
 Y_t=\sum_l 1_{\{A_l\le t<A_l+E_l\}} .
$$
The spacings from the $i$th to the $(i+1)$st ordered arrival are independent exponentials of rates $n-i$. Sorting the iid arrival times leaves the sequence of independent service lifetimes independent of the spacings. The last horizon is infinite. Between arrivals the queue reward rate is $Y_t/i$. Therefore the previously established queue representation gives
$$
 C_n\overset d=\int_0^\infty (Y_t/X_t)\,1_{\{X_t>0\}}\,dt,
$$
with zero ratio by convention at $X_t=0$. We use this representation as a coupling below.

For $t>0$ set $p=1-e^{-t}$, $q=te^{-t}$, $\theta=q/p$ and $\lambda=np$. At any fixed $t$, $X_t$ is binomial $(n,p)$; conditional on $X_t$, $Y_t$ is binomial $(X_t,\theta)$. Define the iid influence function
$$
 I(A,E)=\int_0^\infty
 \frac{1_{\{A\le t<A+E\}}-\theta\,1_{\{A\le t\}}}{p}\,dt.
$$
It is centered and has an exponential moment of its absolute value in a neighborhood of zero. Indeed, its positive integral is at most $E$ because $(1-\theta)/p\le1$, which follows from $t+e^{-t}\ge1$. The negative integral is at most a constant times $1+\log^+(1/(A+E))$, since $\theta/p$ is integrable near infinity and is $O(1/t)$ at zero. The sum $A+E$ has Gamma$(2,1)$ law, so these upper bounds have the needed exponential moments by Cauchy–Schwarz. Absolute integrability permits Fubini in the centering calculation.

Set $B_n=\int_0^\infty \theta\,dt+n^{-1}\sum_{l=1}^n I(A_l,E_l)$. We claim
$$
 \|C_n-B_n\|_2=O(1/n).
$$
Subtract $\theta+(Y_t-\theta X_t)/\lambda$ from the cost integrand, and let $D_t$ be the difference. Conditional binomial variance gives exactly
$$
 E D_t^2=\theta^2 P(X_t=0)
 +\frac{\theta(1-\theta)}{\lambda^2}
 E\!\left[\frac{(X_t-\lambda)^2}{X_t};\,X_t>0\right].
$$
For $\lambda\ge1$ the expectation is uniformly bounded. On $X_t\ge\lambda/2$ its contribution is at most $2\operatorname{Var}(X_t)/\lambda\le2$. On $0<X_t<\lambda/2$ it is at most $\lambda^2e^{-\lambda/8}$ by the binomial Chernoff bound. For $\lambda<1$ it is at most $E X_t=\lambda$ since each positive integer $X_t$ is larger than $\lambda$.

The interval $\lambda<1$ has length $O(1/n)$ as $n\to\infty$. There $\|D_t\|_2=O(1)$, using $1-\theta\le t$ (a service begun by time $t$ dies by time $t$ with probability at most $1-e^{-t}$) and $p\asymp t$. On the rest of the half-line,
$$
 \|D_t\|_2\le\theta e^{-np/2}
   +\frac{K}{n}\frac{\sqrt{\theta(1-\theta)}}p .
$$
The second summand has integral $O(1/n)$, being $O(t^{-1/2}/n)$ at zero and $O(\sqrt t e^{-t/2}/n)$ at infinity. The first has integral $O(1/n)$ on $[0,1]$ since $p\ge t/2$, and exponentially small integral on $[1,\infty)$ since $\theta$ is integrable. Minkowski's integral inequality proves the claim. In particular the centered variables
$$
 U_n=\sqrt n(C_n-E C_n),\qquad V_n=n^{-1/2}\sum_{l=1}^n I(A_l,E_l)
$$
satisfy $\|U_n-V_n\|_2=O(n^{-1/2})$.

## Uniform exponential control

The prefix formula identifies $Z_i$ marginally as a sum of independent exponentials with respective means $j/(n-i+j)$ for $1\le j\le i$. In particular its largest scale is at most $i/n$ and the sum of squared scales at most $i^3/n^2$. For $W_i=\sqrt n\,\delta_i(Z_i-EZ_i)$ put $a_i=\sqrt n\,\delta_i i/n$, $v_i=\sqrt n\,\delta_i i^{3/2}/n$. The series of $-\log(1-y)-y$ gives the two-sided real bound
$$
 \log E e^{s W_i}\le \frac{s^2v_i^2}{2(1-|s|a_i)}
 \quad (|s|a_i<1).
$$
Here $\delta_i=1/i-1/(i+1)$ for $i<n$ and $\delta_n=1/n$. By summation by parts $A_*=\sum_i a_i=H_n/\sqrt n$, $V_*=\sum_i v_i\le3$, where $H_n=\sum_{i=1}^n1/i$. Apply Hölder with reciprocal exponents
$$
 \gamma_i=|s|a_i+(1-|s|A_*)v_i/V_*.
$$
These positive weights sum to one if $|s|A_*<1$. Substitution yields
$$
 \log E e^{sU_n}\le \sum_i\frac{s^2v_i^2}{2(\gamma_i-|s|a_i)}
 =\frac{s^2 V_*^2}{2(1-|s|A_*)}.
$$
In particular $\|U_n\|_2\le3$, either by its second derivative or by Minkowski. Since $V_n$ has constant standard deviation $\sigma=\|I\|_2$, the $L^2$ comparison implies $\sigma\le3$.

## Comparing complex transforms on the expanding disks

The single influence transform is analytic and nonzero near zero by its exponential moment and its value 1 at the origin. Choose its analytic logarithm vanishing at zero. Uniformly for complex $|z|\le c\sqrt{\log n}$, its Taylor expansion therefore gives
$$
 E e^{zV_n}=\exp\!\left(\frac{\sigma^2 z^2}{2}
                  + O(|z|^3/\sqrt n)\right).
$$
It follows that $|E e^{zV_n}|\ge \exp(-\tfrac92 |z|^2-o(1))$. For real $a=\operatorname{Re}z$, integration of the exponential derivative along the segment joining $U_n,V_n$, followed by Cauchy–Schwarz, gives
$$
 |E e^{zU_n}-E e^{zV_n}|
 \le |z|\,\|U_n-V_n\|_2
       \{(E e^{2aU_n})^{1/2}+(E e^{2aV_n})^{1/2}\}.
$$
For the first root use the Hölder estimate at $2a$. For the second use the iid Taylor expansion at $2a$ (whose range may be enlarged by any fixed constant). Uniformly on the disk the brace is bounded by $2\exp((9+o(1))|z|^2+o(1))$, since $\sqrt{\log n}\,H_n/\sqrt n=o(1)$. Consequently
$$
 \frac{|E e^{zU_n}-E e^{zV_n}|}{|E e^{zV_n}|}
 \le O(\sqrt{\log n})\,n^{-1/2+(27/2+o(1))c^2}.
$$
For $c<1/\sqrt{27}$ this tends to zero. The nonvanishing of the comparison transform then implies the nonvanishing of $E e^{zU_n}$ everywhere on the disk for sufficiently large $n$. Multiplication by the nonvanishing centering factor and the substitution $t=\sqrt n\,z$ give the stated result.

## Sources and scope

The triangular recursion identifying the matching law is from Johan Wästlund, *Moment generating functions in combinatorial optimization: Bipartite matching*, equation (9), Theorem 8. https://arxiv.org/html/2602.07563v1

The square-case Gaussian limit and alternative sampling formulation have prior sources. Gilles Mordant, *A central limit theorem for the random assignment problem*. https://arxiv.org/abs/2608.05123

Johan Wästlund, *The random assignment problem: sampling and a central limit theorem*, Lund University, September 24, 2026. https://www.maths.lu.se/kalendarium/?evenemang=workshop-complexity-problems-theoretical-computer-science-neural-networks-clt
