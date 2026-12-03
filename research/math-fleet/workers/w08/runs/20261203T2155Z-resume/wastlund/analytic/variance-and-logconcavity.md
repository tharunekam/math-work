# A zero-free disk for every matching size

For the cost and notation of the rectangular paper, the following bound applies to all positive integers $k\le m,n$, including perfect matchings:
$$
 F(t)\ne0\quad\text{if}\quad
 |t|<\frac{mn/k}{3\sqrt{1+4/\pi^2}\sqrt{k}}.
$$
The bound loses a factor of order $\sqrt{k}$ compared with Conjecture 11. Two ingredients are an exact law for each queue prefix and log-concavity of the minimum-cost density.

## Prefix law

Let $E_p$ be independent rate-one exponential lifetimes and $T_r$ independent exponential stage lengths of rates $m-r$, independent of the lifetimes. Set $T_m=+\infty$ if needed. Let
$$
 Z_i=\sum_{p=1}^i \min(E_p,T_p+\cdots+T_i),\qquad
 \delta_i=1/h_i-1/h_{i+1},\qquad h_i=n-k+i,\quad h_{k+1}=\infty.
$$
The queue reward has law $C_{k,m,n}\overset d=\sum_i\delta_i Z_i$ by summation by parts. For $m>k$ this follows from the binomial-observable recurrence in the rectangular paper. For $m=k$ one may let the real queue parameter $m'>m$ decrease to $m$. The MGF identity with the rational recurrence holds algebraically for $m'>k$ with $s_i=t/h_i$. The recurrence has a continuous limit near zero since $d=0$ uses the separate canceled equation $G_{i,0}=G_{i-1,0}+s_iG_{i,1}$. All $d>0$ have nonsingular denominators near zero. The limiting recurrence at the integer endpoint is Wästlund's for the matching MGF. Couple all stage lengths as unit exponential clocks divided by $m'-r$; dominated convergence of the Laplace transform for real $t<0$ gives the asserted queue law.

**Claim.** For a real $s$ near zero,
$$
 E e^{s Z_i}=\prod_{j=1}^i \frac{m-i+j}{m-i+j(1-s)}.
$$
For $i=m$ every customer runs to completion, so the formula is immediate from $Z_m=\sum_{p=1}^m E_p$. For $i<m$ set $x_p=\exp(T_p+\cdots+T_i)$, $x_{i+1}=1$. The joint density of $x_1>\cdots>x_i>1$ is $A x_1^{-m}$, $A=\prod_{r=1}^i(m-r)$. Indeed, $T_p=\log(x_p/x_{p+1})$ and the triangular Jacobian and exponential densities cancel all powers of $x_p$ for $p>1$. After integrating out the lifetimes, the integrand is a product of $f(x_p)=(1-s x_p^{s-1})/(1-s)$, whose primitive vanishing at 1 is $I(x)=(x-x^s)/(1-s)$. Integrate over $x_2,\ldots,x_i$ by symmetry, then integrate by parts:
$$
 E e^{s Z_i}
 =\frac A{(i-1)!}\int_1^\infty x^{-m} f(x) I(x)^{i-1}\,dx
 =\frac{mA}{i!}\int_1^\infty x^{-m-1} I(x)^i\,dx.
$$
The boundary terms vanish for real $s$ sufficiently close to zero since $i<m$. Substitute $y=x^{-(1-s)}$ and apply the beta integral. More explicitly the integral without $mA/i!$ becomes $(1-s)^{-i-1}B((m-i)/(1-s),i+1)$, yielding the displayed product.

In particular $\operatorname{Var} Z_i=\sum_{j=1}^i[j/(m-i+j)]^2\le i^3/m^2$, since $j/(m-i+j)\le i/m$. The $L^2$ triangle inequality for centered variables, followed by summation by parts, gives
$$
 \sigma(C)\le m^{-1}\sum_{i=1}^k\delta_i i^{3/2}
 =m^{-1}\sum_{i=1}^k\frac{i^{3/2}-(i-1)^{3/2}}{h_i}
 \le\frac{3k}{2mn}\sum_{i=1}^k i^{-1/2}
 \le\frac{3k^{3/2}}{mn}.
$$
Here $h_i\ge ni/k$. No independence between prefixes is assumed.

## Real tilting and the characteristic function

Fix one $k$-matching $M$. Its optimality chamber is defined by all linear inequalities $L_M(x)\le L_N(x)$ for other $k$-matchings $N$, together with nonnegative coordinates. The edge-cost product density times the chamber indicator is log-concave. Its pushforward by the nonzero linear map $L_M$ has log-concave density by the Prékopa marginal theorem. Ties have probability zero. The row and column permutations act transitively on $k$-matchings and preserve the product density, so the unconditional cost density is a constant multiple of this pushforward density. Every real exponential tilt in the MGF domain also has log-concave density.

Write $\sigma_a^2=(\log F)''(a)$. The one-dimensional log-concave skewness inequality of Bubeck and Eldan [2, Lemma 2] gives $|(\log F)'''(a)|\le2\sigma_a^3$. Thus $|(\sigma_a^{-1})'|\le1$ and $\sigma_a^{-1}\ge\sigma_0^{-1}-|a|$. The tilted variance exists for $a<R=mn/k$, for example from Wästlund's pole formula [1, Proposition 9] and the Laplace representation above.

For every real centered variable $Y$ with standard deviation $\sigma>0$, $g(b)=E\cos(bY)$ satisfies $|g'|\le\sigma\sqrt{1-g^2}$ by Cauchy–Schwarz and $E\cos^2(bY)\ge g(b)^2$. Integrating the differential inequality (or first replacing $g$ by $(1-\epsilon)g$ and taking the limit) gives $\arccos g(b)\le\sigma|b|$. Therefore $E e^{ibY}\ne0$ if $|b|\sigma<\pi/2$. Apply this to the centered $a$-tilted cost. Then $F(a+ib)$ is nonzero whenever $a<R$ and $|a|+2|b|/\pi<1/\sigma_0$. The claimed disk follows by Cauchy–Schwarz and the preceding variance bound. Its radius is less than $R$.

[1] Johan Wästlund, *Moment generating functions in combinatorial optimization: Bipartite matching*, 2026. https://arxiv.org/html/2602.07563v1

[2] Sébastien Bubeck and Ronen Eldan, *The entropic barrier: a simple and optimal universal self-concordant barrier*, 2014 preprint, published as *The Entropic Barrier: Exponential Families, Log-Concave Geometry, and Self-Concordance*. https://arxiv.org/abs/1412.1587
