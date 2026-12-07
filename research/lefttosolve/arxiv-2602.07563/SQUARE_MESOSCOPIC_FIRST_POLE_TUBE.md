# A finite-square edge tube of width x^(3/4)/(log x)^(1/4)

Let $C_k$ be the optimum perfect matching cost on the independent unit-exponential $k$-by-$k$ board and write $t=x+iy=k^2(1-u)$. There are absolute $c,\eta>0$ and $x_0<\infty$ for which the physical transform $\mathbb E e^{ku C_k}$ is nonzero whenever
$$
 x_0\le x\le\eta\sqrt{k},\qquad |y|\le c\,x^{3/4}/(\log x)^{1/4}.          \tag{1}
$$
The limiting square profile $S(t)$ is zero-free in the same widening region without the upper condition on $x$. This extends the [finite-square square-root tube](SQUARE_FINITE_POISSON_TUBE.md) on a growing interval of ranks and pole coordinates. The proof compares the true finite product in that paper to a truncated process with a uniform tilted variance estimate.

## Truncate at a number of jumps, then tilt in holding-time coordinates

Let $E_i$ be independent rate-one exponential interarrival times, $T_j=\sum_{i\le j}E_i$, $s(v)=i$ on interval $i$, $A(v)=\int_0^v s(w)dw$ and $L_j=A(T_j)=\sum_{i\le j}iE_i$. Put
$$
 I_N(t)=\int_0^{T_N}e^{-A(v)/t}dv
       =\sum_{j=1}^N q_j t(1-e^{-L_j/t}),\quad
 q_j=1/[j(j+1)]\ (j<N),\quad q_N=1/N,
 \qquad S_N^*(t)=\mathbb E e^{I_N(t)} .
$$
The weights sum to one by telescoping. In the limit $S(t)=\mathbb E\exp(\int_0^\infty e^{-A(v)/t}dv)$ for $\Re t>0$. For real $x>0$ replace $E_i$ by $xH_i$, where the $H_i$ are independent $\operatorname{Exp}(x)$. Define
$$
 B(H)=1-\sum_j q_j e^{-\sum_{i\le j}iH_i},\qquad D(H)=\sum_i H_i-B(H).
$$
Then $I_N(x)=x B(H)$. The function $B$ is concave, and its $i$th derivative is between zero and $i\sum_{j\ge i}q_j=1$. Thus $D$ is convex, is increasing in each coordinate, and is bounded below by $\sum H_i-1$. On the positive orthant, $D_i=\partial_iD>0$. The positive measure with density proportional to $e^{-xD}$ is the real tilted law for $S_N^*(x)$. For complex $t$ with $\Re t>0$ analytic continuation gives $S_N^*(t)=t^N\int e^{-tD(H)}dH$.

In logarithmic holding coordinates $h_i=\log H_i$, the Hessian of the negative log density is bounded below by $\operatorname{diag}(xD_i H_i)$, because the other Hessian term is its congruence of $x\nabla^2D\succeq0$. The Brascamp–Lieb variance inequality therefore gives
$$
 \operatorname{Var}_x D\le x^{-1}\sum_i\mathbb E_x[D_i H_i]=N/x^2 .
$$
The equality follows by integrating $\partial_{H_i}(H_i e^{-xD})$ over that coordinate; the boundary terms vanish. Smoothness and exponential tails justify truncation in the variance formula. Center the characteristic function and use $\cos h\ge1-h^2/2$. Since $|t/x|^N\ge1$,
$$
 |S_N^*(x+iy)|\ge S_N^*(x)[1-Ny^2/(2x^2)]                            \tag{2}
$$
when its right side is positive. The underlying variance inequality is equation (1.3) of [Carlen, Cordero-Erausquin and Lieb](https://arxiv.org/abs/1106.0709).

## Uniform relative errors at the truncation

Throughout let $r=1/\Re(1/t)=x+y^2/x$. Pointwise $\Re I_N(t)\le I_N(r)$ by the real integrand bound. The real observable $I_N(r)$ increases in every $E_i$, by its telescoped representation. For the unit exponential product law and any nonnegative decreasing function $f(L_N)$, opposite monotonicity (the product-measure correlation inequality) gives
$$
 \mathbb E[e^{\Re I_N(t)} f(L_N)]\le S_N^*(r)\,\mathbb E f(L_N)\le S(r)\,\mathbb E f(L_N).
$$
The real limiting growth bound $1\le S(x)\le e^{64\sqrt x}$ and convexity of $\log S(1/\lambda)$ in $\lambda>0$ follow from the finite-square positive Laplace representation and locally uniform convergence. Its negative derivative in $\lambda$ is at most $2\log S(2/\lambda)/\lambda$. Integration yields
$$
 S(r)/S(x)\le \exp(C y^2/x^{3/2})\quad(r\ge x).
$$

Take $N=\lceil L\sqrt{x\log x}\rceil$ for a sufficiently large absolute constant $L$; then $N\le x$ for all sufficiently large $x$. When $x\le r\le2x$, for any fixed positive constants $C_0,c_0$ we have, by increasing $L$ if necessary,
$$
 \mathbb E\{\exp[(C_0x/N)e^{-c_0 L_N/r}]-1\}=o(1).                  \tag{3}
$$
To see this expand the exponential. Its coefficient at power $j$ is multiplied by $\prod_{i=1}^N (1+c_0 j i/r)^{-1}$. For $1\le j\le x/N$ this is at most $\exp[-c_1 j N^2/x]$, using $\log(1+h)\ge c h$ on a bounded interval. This part sums to at most $\exp[(C_0x/N)e^{-c_1N^2/x}]-1=o(1)$. For larger $j$, monotonicity bounds the product by $e^{-c_2N}$, so the remaining terms sum to at most $\exp(C_0x/N-c_2N)=o(1)$. The bounds are uniform in $r$ in the indicated range.

For the limiting profile, $|I_\infty(t)-I_N(t)|\le (r/N)e^{-L_N/r}$ since $s\ge N+1$ after $T_N$. Using $|e^z-1|\le e^{|z|}-1$ and (3) gives $|S(t)-S_N^*(t)|\le o(1)S(r)$. In particular $S_N^*(x)\ge(1-o(1))S(x)$.

## Transfer to the literal finite physical product

Use the exact finite square identity from [the finite Poisson construction](SQUARE_FINITE_POISSON_TUBE.md),
$$
 S_k(t)=\mathbb E\prod_{j=1}^{k-1}(1+J_j(t)/k),\qquad
 J_j(t)=\int_0^{T_j}\exp\left[-\int_0^v\left(\frac{ks}{(k-s)t}-\frac1{k-s}\right)dw\right]dv .
$$
For $r\le k/2$ the real part of the exponent's integrated rate is at least $A(v)/(2r)$, and hence $|J_j(t)|\le2r$. Indeed the real pointwise rate divided by $s/r$ is $(k-r/s)/(k-s)\ge1-r/k$. Up to $T_N$, with $N\le k/2$, the complex rate differs from $s/t$ by at most $C(N+r)s/(kr)$ provided $r\le2x$. The integrated difference is bounded by $C(N+r)A(v)/(kr)$. Apply the mean-value integral to the two exponentials along their joining segment, whose modulus has the common majorant $e^{-A(v)/(2r)}$. Since $dA/dv\ge1$, the integral error up to $T_N$ is at most $C r(N+r)/k$.

For $j\ge N$ the extra finite tail costs at most $(2r/N)e^{-L_N/(2r)}$, by $dA/dv\ge N+1$ there. For $j<N$ use $|J_j|+|I_N|\le3r$. Also $|\log(1+J_j/k)-J_j/k|\le C r^2/k^2$ when $2r/k\le1/2$. Averaging the $k-1$ integrals and accounting for their number gives the pathwise estimate
$$
 \left|\sum_{j=1}^{k-1}\log(1+J_j/k)-I_N(t)\right|
 \le C r(N+r)/k+(C r/N)e^{-L_N/(2r)}.                                \tag{4}
$$
The logarithms here are principal. Exponentiation, the monotone correlation bound, and (3) imply
$$
 |S_k(t)-S_N^*(t)|/S(x)
 \le [S(r)/S(x)]\left(e^{C' x^2/k}(1+o(1))-1\right).
$$
For $|y|\le c x^{3/4}/(\log x)^{1/4}$ the ratio $S(r)/S(x)$ is bounded as $x\to\infty$. Choose $c$ small enough that $Ny^2/(2x^2)\le1/4$. Choose $\eta$ small enough and then $x_0$ large enough that the last upper bound is below $1/4$ throughout (1). Equation (2) then proves nonvanishing for the finite residual and for the limiting profile. The physical pole prefactor $[(k-1)!/k^{k-1}](1-u)^{-(2k-1)}$ is nonzero throughout (1).
