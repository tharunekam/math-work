# The square mesoscopic tube up to the two-thirds rank scale

The [finite-square mesoscopic tube](SQUARE_MESOSCOPIC_FIRST_POLE_TUBE.md) remains valid on the larger interval
$$
       x_0\le x\le \eta k^{2/3},\qquad |y|\le c x^{3/4}/(\log x)^{1/4},
       \qquad t=k^2(1-u)=x+iy .                                        \tag{1}
$$
Here $c,\eta>0$ are absolute and $x_0$ is sufficiently large. The improvement comes from retaining real spectral shifts inside the path integral. In the estimates below, $r=x+y^2/x$, $N=\lceil L\sqrt{x\log x}\rceil$, $L_j=\sum_{i\le j}iE_i$, $A(v)=\int_0^v s(w)dw$ and
$$
 I(v_0)=\int_0^\infty e^{-A(w)/v_0}dw \qquad(\Re v_0>0).
$$
These are the same Poisson paths as in the preceding proof. In particular $S(v_0)=\mathbb E e^{I(v_0)}$, $I(v_0)$ is coordinatewise increasing in the gaps for positive real $v_0$, and $S(v)/S(x)\le\exp[C(v-x)/\sqrt x]$ for real $v\ge x$. All estimates may assume $N\le x$, $x\le r\le 2x$, $r/k$ sufficiently small and $N<k/2$.

### A quadratic cost is paid by a spectral shift

For real $v>0$, $I(v)$ is a convex combination of $v(1-e^{-L_j/v})$ with weights $1/[j(j+1)]$. The derivative of each term is $1-(1+z)e^{-z}$, $z=L_j/v$. The inequality
$$
 1-(1+z)e^{-z}\ \ge\tfrac12(1-e^{-z})^2
$$
is equivalent to $\sinh z\ge z$. Differentiation of the bounded derivatives and Jensen's inequality therefore give
$$
 I'(v)\ge I(v)^2/(2v^2).                                               \tag{2}
$$
For $v\le v'\le2v$, integration and monotonicity yield $I(v')-I(v)\ge(v'-v)I(v)^2/(8v^2)$. This is a deterministic inequality for every Poisson history.

### Compare the finite product to the infinite profile

Write $A_k(t)=\sum_{j<k}\log(1+J_j(t)/k)$ using the finite product in the preceding proof. We show that for suitable absolute $C$ and $r_2=r+Cr^2/k$,
$$
 |A_k(t)-I(t)|\le I(r_2)-I(r)+C N^2/k+(Cr/N)e^{-L_N/(2r)}.           \tag{3}
$$
First, the finite complex integrand everywhere has modulus at most $e^{-A/R}$ for $R=r/(1-r/k)$. For the first $N$ holding intervals the integrated finite and infinite complex rates differ by at most $\epsilon A/r$, where $\epsilon=C_0(N+r)/k$ and $C_0$ is absolute. Thus the difference of the two integrands has modulus at most
$$
 e^{-A/r}(e^{\epsilon A/r}-1)=e^{-A/r_1}-e^{-A/r},
 \qquad r_1=r/(1-\epsilon).
$$
Increase $C_0$ so $r_1\ge R$. For $j\ge N$, comparison through $T_N$ and the two subsequent tails bound $|J_j(t)-I(t)|$ by $I(r_1)-I(r)+(Cr/N)e^{-L_N/(2r)}$. The tail estimate uses $R\le2r$ and $s\ge N+1$ after $T_N$. For $j<N$ the sum of the absolute integrals is at most $2I(r_1)$. The averaging deficit for the $k-1$ factors costs at most $I(r_1)/k$. Since $|J_j|\le I(r_1)\le r_1$ and $r_1/k\le1/2$, the sum of all logarithmic remainders is at most $C I(r_1)^2/k$. Combining gives the right side of (3) with $I(r_1)-I(r)$ and an additional $C[(N+1)I(r_1)+I(r_1)^2]/k$. The elementary inequality $2(N+1)I(r_1)\le (N+1)^2+I(r_1)^2$ leaves only a deterministic $C N^2/k$ and a square. By (2) the square is covered by $I(r_2)-I(r_1)$ when $r_2-r_1$ is a sufficiently large multiple of $r_1^2/k$. Since $N\le r$ this is possible with the stated $r_2$. This proves (3).

Because $\Re I(t)\le I(r)$, exponentiating the error bound gives
$$
 |S_k(t)-S(t)|\le e^{CN^2/k}\mathbb E
     \left[e^{I(r_2)}\exp((Cr/N)e^{-L_N/(2r)})\right]-S(r).
$$
The two factors inside the expectation are oppositely monotone in the independent exponential gaps. Their product expectation is bounded above by the product of expectations, using bounded monotone approximations if necessary. Estimate (3) of the preceding proof gives $1+o(1)$ for the second factor's expectation upon choosing $L$ large. Hence
$$
 \frac{|S_k(t)-S(t)|}{S(x)}
 \le \frac{S(r)}{S(x)}
        \left[(1+o(1))\exp(CN^2/k+C r^2/(k\sqrt x))-1\right].        \tag{4}
$$
The same preceding proof gives $|S(t)|\ge S(x)/2$ at all sufficiently large $x$ after reducing $c$. In (1), $S(r)/S(x)$ is bounded, $N^2/k=O(x\log x/k)=o(1)$ uniformly as $x\to\infty$, and $r^2/(k\sqrt{x})\le C\eta^{3/2}$. Choose $\eta$ small and then $x_0$ large to put (4) strictly below $1/2$. Therefore the finite residual and the finite matching transform are nonzero in (1).
