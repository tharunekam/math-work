# The spacing residual can have negative joint cumulants

In the $3$-by-$3$ matching residual representation, let $X=T_1$ and $Y=T_2$ be its two nontrivial individual summands ($T_3=0$). Then
$$
 \kappa(\underbrace{X,\ldots,X}_{15},Y)
 =-\frac{7175494327376375}{61917364224}.
$$
In fact $\kappa(X,\ldots,X,Y)$ has each sign infinitely often as the number of copies of $X$ varies. These variables are the individual spacing residuals obtained after removal of the independent gamma factor. They are distinct from the integrated queue prefixes in earlier mixed-cumulant counterexamples. The result concerns joint cumulants of the residual vector. It gives no sign determination for the scalar cumulants of its sum or of the matching cost.

## Exact transform with two marks

Use the [spacing law through the square endpoint](saturated-spacing-review.md). Set $b_1=1/3$, $b_2=2/3$, $c_s=1-b_s$. Let $U=H_2-H_1\sim\operatorname{Exp}(2c_2)$, $V=H_3-H_2\sim\operatorname{Exp}(c_1)$ independently. For $0\le t<V$ the conditional tail of $Y$ is $b_1e^{-c_1t}$, and beyond this interval it is zero. For $0\le t<U$ the conditional tail of $X$ is $b_2e^{-c_2t}$. For $t=U+v$ with $0\le v<V$, it is $b_1e^{-c_2U-c_1v}$, and afterward it is zero. The two residual lifetimes are conditionally independent given $U,V$. Their nonzero indicators are independent Bernoulli variables with parameters $2/3$ and $1/3$.

Define $f_s(z,t)=\int_0^t e^{-(c_s-z)h}\,dh$. Conditional on $U,V$, the two factors of the marked MGF are
$$
 1+x b_2 f_2(x,U)+x b_1 e^{-(c_2-x)U} f_1(x,V),
 \qquad 1+y b_1 f_1(y,V).
$$
These are the usual transforms obtained by integrating survival probabilities, with the atom at zero included. For an exponential $W$ of rate $\rho$, integration over two ordered simplices gives
$$
 E f_s(z,W)=\frac1{\rho+c_s-z},\qquad
 E[f_s(x,W)f_s(y,W)]
 =\frac{(\rho+c_s-x)^{-1}+(\rho+c_s-y)^{-1}}{\rho+2c_s-x-y}.
$$
Since the variables are considered near the origin, all integrals involved are finite. Writing $Q(z)=(2c_1-z)^{-1}$ and $K(x,y)=(Q(x)+Q(y))/(3c_1-x-y)$ gives the full joint transform
$$
 M(x,y)=\left(1+\frac{x b_2}{3c_2-x}\right)(1+y b_1Q(y))
 +\frac{2c_2 x b_1}{3c_2-x}\big[Q(x)+y b_1K(x,y)\big].
$$

## Sign and order of the negative cumulant

Set $g(x)=\partial_y\log M(x,0)$. Differentiating this normalized joint MGF gives
$$
 g(x)=\frac{9x^3-51x^2+98x-72}{12(x-2)(3x^2-11x+12)}
 =\frac14-\frac1{3(x-2)}+\frac{x-2}{3x^2-11x+12}.
$$
In particular $g(0)=1/4$, the mean of $Y$. The coefficient $[x^{15}]g=-8192372573/92442129447518208$ has the stated negative sign. Multiplication by $15!$ gives the displayed joint cumulant. The [exact arithmetic check](check-residual-joint-cumulant.py) reconstructs the marked transform symbolically and evaluates the coefficient separately by a rational recurrence.

For the sign pattern, let $\theta=\arccos(11/12)$. Substituting $x=2z$ in the partial fractions gives
$$
 g(2z)=\tfrac14+\frac1{6(1-z)}
       +\frac{z-1}{6(1-2z\cos\theta+z^2)}.
$$
For each $p\ge1$, the Chebyshev generating function, or the sine addition formula, yields
$$
 [x^p]g(x)=\frac{2^{-p}}6
 \left[1-\frac{\cos((p+1/2)\theta)}{\cos(\theta/2)}\right].
$$
If $e^{\mathrm i\theta}$ were a root of unity then $2\cos\theta=11/6$ would be a rational algebraic integer, hence an integer. Therefore the rotated phases are dense on the circle. Both strict sign regions are nonempty since $0<\cos(\theta/2)<1$. Each is visited infinitely often. The corresponding mixed cumulants have the same signs as these coefficients.
