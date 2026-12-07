# Sign changes for the final pair of residual times

For every $3\le i\le m$, let $X=T_{i-2}$ and $Y=T_{i-1}$ in the saturated spacing law. Their complete joint law depends only on $m$, since their two final gaps have rates $2(1-2/m)$ and $1-1/m$, independently of $i$. The mixed cumulant with one copy of $X$ and any positive number of copies of $Y$ is strictly positive. With the roles reversed there is a transition: all orders with one copy of $Y$ and at least one copy of $X$ are positive for $m\ge15$, whereas both signs occur infinitely often for $3\le m\le14$.

Use $b=1/m$, $c=1-b$, $b_2=2b$, $c_2=1-2b$. The two-spacing formula in [the exact counterexample](residual-joint-cumulants.md) holds with these constants, by the same conditional calculation. For $f=f_1$ as defined there and $V\sim\operatorname{Exp}(c)$, the identity
$$
 E[f(0,V)f(x,V)]-Ef(0,V)\,Ef(x,V)
 =\frac1{2(2c-x)(3c-x)}
$$
follows by subtracting the product of the two integrated-tail means. Differentiation and cancellation in the marked formula give
$$
 \begin{aligned}
 \partial_y\log M(x,0)-EY&=
 \frac{x}{(3m-3-mx)\,[mx^2-(5m-4)x+6m-6]},\\
 \partial_x\log M(0,y)-EX&=
 \frac{y}{3(m-1)(2-y)(3m-3-my)} .
 \end{aligned}
$$
The second expression is a positive constant times $y$ times two geometric series in $y$ with strictly positive coefficients. Thus all claimed cumulants in its direction are strictly positive.

In the first expression the discriminant of the quadratic is $m^2-16m+16$, positive for integer $m\ge15$. Both roots are positive, by their positive sum and product. Expanding all three inverse linear factors as geometric series proves strict positivity at every positive order.

For $4\le m\le14$ the two roots are conjugate nonreal numbers of modulus $\rho=\sqrt{6(1-1/m)}$, strictly below the real pole $3(1-1/m)$. None of these poles is cancelled. The conjugate pair gives a nonzero oscillatory leading coefficient $2|A|\rho^{-p}\cos(p\theta+\phi)$ by partial fractions. When $\theta/(2\pi)$ is irrational, density gives subsequences bounded away from zero with both signs. When the rotation is rational its orbit has length at least three, the cosine values on it sum to zero, and they are not all zero. The same conclusion follows by periodicity. The smaller contribution of the real pole cannot change the signs along these subsequences. At $m=3$ the real and conjugate poles have equal moduli; the separate exact cosine formula and irrationality argument in the linked proof establish both signs there. Multiplying these coefficients by the positive factorials gives the statements about cumulants.

The result covers the two families with one marked copy of one variable. It has no implication that cumulants with multiple copies of both variables, or cumulants of the total matching cost, share either sign pattern.
