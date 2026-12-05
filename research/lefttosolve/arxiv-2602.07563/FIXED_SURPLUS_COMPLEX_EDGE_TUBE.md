# A widening physical edge tube for every nonzero fixed surplus

Fix integers $a,b\ge0$ with $B=\max(a,b)>0$. In the [symmetric fixed-surplus profile](FIXED_INTEGER_SURPLUS_EDGE_PROFILE.md) let $S=S^{a,b}$, $t=x+iy=k^2(1-u)$, and define
$$
 V_B(x)=\sum_{j=1}^\infty\frac1{Bj(Bj+x)},\qquad x\ge0.
$$
For every $x\ge0$ and $y^2 V_B(x)<2$,
$$
 |S(x+iy)|\ \ge\ S(x)\,[1-y^2 V_B(x)/2]>0.                         \tag{1}
$$
Any compact part of this region transfers to zero-free microscopic neighborhoods of the finite physical natural numerators for all sufficiently large ranks. At the imaginary axis the half-width is $\sqrt{12}B/\pi$. For $x>0$, writing $H=x/B$, one has $V_B(x)\le(1+\log(1+H))/(Bx)$ by bounding the decreasing summand after its first term by an integral. Thus the tube half-width grows at least as $\sqrt{2Bx/(1+\log(1+x/B))}$. This corresponds to finite matching transforms with both dimensions approaching saturation, including $k$-by-$(k+B)$ boards. No full half-plane conclusion is assumed.

## A finite Laplace representation with coordinatewise convex potential

By transposition orient $b=B>0$. For real $t>0$ truncate the birth formula after its $N$th jump. Its successive holding times $T_j$ are independent exponentials of rates $t+bj$, $1\le j\le N$. Put $P_0=1$, $P_j=\exp[-\sum_{l=1}^j(a+l)T_l]$ and
$$
 B_N=\sum_{j=1}^N \frac{P_{j-1}-P_j}{a+j},\qquad
 U_N=-\log(1-aB_N)/a\ (a>0),\qquad U_N=B_N\ (a=0).
$$
The discarded discounted reward is at most $1/(a+N+1)$, and $0\le U_N\le L_a$ with $L_a=\log(1+a)/a$, $L_0=1$. For $a>0$ telescoping gives
$$
 1-aB_N=\sum_{j=0}^N c_jP_j,\quad
 c_0=(a+1)^{-1},\quad c_j=a/[(a+j)(a+j+1)]\ (1\le j<N),\quad c_N=a/(a+N).
$$
The $c_j$ sum to one and $\sum_{j\ge i}c_j=a/(a+i)$. Consequently $U_N$ is concave by convexity of the logarithm of a sum of exponentials of affine functions. Its derivative in $T_i$ is $(a+i)/a$ times the tail probability of $j\ge i$ under the weights proportional to $c_jP_j$. As $P_j$ decreases in $j$, that tail probability is at most its unweighted value $a/(a+i)$, by the elementary opposite-monotonicity covariance inequality. For $a=0$, telescoping yields $U_N=1-\sum_{j=1}^{N-1}P_j/[j(j+1)]-P_N/N$, also concave, with the $i$th derivative between zero and $i[\sum_{j=i}^{N-1}1/(j(j+1))+1/N]=1$.

It follows that $D_N=\sum_iT_i-U_N$ is convex, coordinatewise nondecreasing, and each partial derivative lies in $[0,1]$. In particular $D_N\ge0$ since it vanishes when every holding time is zero. Changing the real rates to the fixed reference rates $bi$ gives the finite holomorphic representation
$$
 S_N(t)=\prod_{i=1}^N(1+t/(bi))\,\mathbb E_{bi}\exp[-tD_N].
$$
For real $t>0$ this is $\mathbb E_{t+bi}\exp(tU_N)$ and tends to $S(t)$. On compact subsets of $\Re t>-b/2$ the complex density with holding rates $t+bi$ has total variation relative to real rates $\Re t+bi$ bounded by $\exp[(\Im t)^2\sum_i(\Re t+bi)^{-2}/2]$. The modulus of the remaining observable is at most $\exp(\max(\Re t,0)L_a)$. Vitali gives local uniform convergence on this half-plane to the continuation of the same profile, including its imaginary axis.

## A uniform variance estimate under the physical tilt

Tilt the base product measure of independent $\operatorname{Exp}(bi)$ by $e^{-xD_N}$ for $x\ge0$. Conditional on all other times, this factor decreases in $T_i$. Thus its conditional mean satisfies $\mathbb E_x[T_i\mid (T_j)_{j\ne i}]\le1/(bi)$. In coordinates $s_i=\log T_i$, the density is proportional to $e^{-W(s)}$, where
$$
 W=\sum_i bi e^{s_i}+xD_N(e^s)-\sum_i s_i.
$$
Write $D_i=\partial_iD_N$. Its Hessian obeys
$$
 \nabla_s^2 W\succeq\operatorname{diag}[(bi+xD_i)T_i],
$$
because the remaining term is $x\operatorname{diag}(T_i)(\nabla_T^2D_N)\operatorname{diag}(T_i)\succeq0$. The Brascamp–Lieb variance inequality in these coordinates therefore gives
$$
 \operatorname{Var}_x D_N\le \mathbb E_x\sum_i\frac{D_i^2 T_i}{bi+xD_i}
 \le\sum_i\frac1{bi(bi+x)}\le V_b(x).
$$
The second inequality uses $0\le D_i\le1$ and the conditional mean estimate. The density is smooth with positive definite Hessian, and all indicated moments are finite; one can apply the variance inequality by truncation. A formulation of the inequality is given in Carlen, Cordero-Erausquin and Lieb, equation (1.3). [Primary source](https://arxiv.org/abs/1106.0709)

Centering the phase and using $\cos v\ge1-v^2/2$ gives $|\mathbb E_x e^{-iyD_N}|\ge1-y^2 V_b(x)/2$. The modulus of the ratio of the explicit rate prefactors at $x+iy$ and $x$ is at least one. This proves (1) for every truncation whenever its lower bound is positive, and locally uniform convergence proves it for $S$. The finite natural numerator transfer follows from the entire edge normalization; its extra canonical product has zeros only at strictly negative real $t$.
