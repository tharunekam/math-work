# A subquadratic sufficient condition with one saturated side

Let $n=k<m$, $|u|<1$, $w=(1-u)^{-1}$, $\lambda=k^2/m$, $g=w/(1+w)=1/(2-u)$, and $P_0=(m-1)_{\underline{k}}/m^k$. The normalized transform $Q(u)=F_{k,m,k}(mu)/(P_0w^k)$ obeys the uniform estimate
$$
 |Q(u)-e^{\lambda g}|
 \le e^{\lambda/(1-k/m)}-e^\lambda
       +\frac{4}{k}(\lambda^2+\lambda)e^\lambda.
$$
In particular the full conjectured disk holds for this saturated family if
$$
 e^{2\lambda/3}
 \left[e^{\lambda k/(m-k)}-1+\frac{4}{k}(\lambda^2+\lambda)\right]<1.
$$
For every fixed $\varepsilon>0$, all sufficiently large $k$ satisfy the full disk whenever $m\ge(2/3+\varepsilon)k^2/\log k$. Transposition applies. This conclusion concerns the open disk; the [half-plane argument](saturated-half-plane.md) proves a stronger domain under its own quadratic dimension condition.

## The triangular operators

Use the [falling-factorial construction](saturated-quadratic.md). On the grid $i=0,\ldots,k$ let $p_l(i)=(i)_{\underline l}$ and $N(\sum_l b_lp_l)=\sum_l |b_l|p_l(k)$. Let $M$ multiply by $i$, and set $T=i\nabla$, where $\nabla$ is backward difference, so $Tp_l=l p_l$. On the span $l\ge d$ set $R_d=w[T+d(w-1)]^{-1}$. It acts diagonally by $w/(l-d+dw)$ and has norm at most $1/d$ since $\Re w>1/2$.

Write $Q_d(i)=Q_{i,d}$ for the joint transform at stage $i$ and exactly $d$ deaths, normalized by the no-death path. The exact row relation is
$$
 Q_d=(I-B_d)^{-1}K_dQ_{d-1},\quad
 B_d=(d/m)R_d M,\quad K_d=m^{-1}R_d M(M-d+1),\quad Q_0=1.
$$
$B_d$ operates on the span starting at $d$ with norm at most $k/m<1$. The map $K_d$ sends the span starting at $d-1$ to the span starting at $d$ and has norm at most $k(k-d+1)/(dm)\le \lambda/d$. Both statements use the nonnegative coefficient multiplication rules proved in the preceding note.

Set $\widehat Q_d=K_d\cdots K_1 1$ by deleting all the $B$ factors. In the norm-convergent Neumann expansion of $Q_d$, this is exactly the choice of zero insertions at every level. Each nonzero multiplicity vector $(j_1,\ldots,j_d)$ contributes at most $(k/m)^{\sum j_a}\lambda^d/d!$ to the norm. Hence for $1\le d\le k$,
$$
 N(Q_d-\widehat Q_d)\le \frac{\lambda^d}{d!}\left[(1-k/m)^{-d}-1\right].
$$
After summing in $d$ and extending the nonnegative upper bounds to infinity the total deviation is bounded by $e^{\lambda/(1-k/m)}-e^\lambda$.

## The terms remaining after deletion

Compute $A_d=m^d\widehat Q_d$ first as a polynomial in $i$, without grid truncation, by $A_0=1$ and $A_d=R_d M(M-d+1)A_{d-1}$. On polynomials supported in $p_l$ for $l\ge d$, use the same diagonal formula for $R_d$. Restriction to the finite grid commutes with every step because all $p_l$ with $l>k$ vanish there and multiplication by $i$ only preserves or increases their index.

$A_d$ has degree at most $2d$. Its coefficient on $p_{2d}$ is $g^d/d!$. Indeed multiplying by the two monic linear factors preserves the leading coefficient at the new highest degree, and $R_dp_{2d}=(g/d)p_{2d}$. The absolute values of *all* coefficients of $A_d$ are bounded termwise in the falling-factorial basis by the coefficients of
$$
 A_d^+(i)=\frac{i^d (i)_{\underline d}}{d!}.
$$
For the induction, replace $R_d$ by the scalar $1/d$ and use positivity of the coefficients of $M(M-d+1)p_l$ for $l\ge d-1$. The resulting recurrence is $A_d^+=M(M-d+1)A_{d-1}^+/d$, giving the displayed polynomial. Its leading coefficient is $1/d!$.

For integer $k$ all $p_l(k)$ are nonnegative. Removing the top coefficients from the polynomial and its coefficient bound gives
$$
 \left|A_d(k)-\frac{g^d}{d!}(k)_{\underline{2d}}\right|
 \le \frac{k^d(k)_{\underline d}-(k)_{\underline{2d}}}{d!}.
$$
Use $|g|\le1$, $(k)_{\underline d}\le k^d$, and
$$
 0\le 1-\frac{(k)_{\underline{2d}}}{k^{2d}}
 \le \binom{2d}{2}\frac1k.
$$
The latter is the union bound for any pair of equal labels among $2d$ independent uniform choices from $k$ labels. It includes $2d>k$. Comparing the last display for $A_d(k)$ with $g^d k^{2d}/d!$ by the triangle inequality yields
$$
 \left|m^{-d}A_d(k)-\frac{(\lambda g)^d}{d!}\right|
 \le \frac{\lambda^d}{d!}\frac{4d^2}{k}.
$$
For $d>k$ all basis functions in $A_d$ vanish at $k$, and the same inequality covers the tail of the exponential series. At $d=0$ there is equality with the constant term 1. Summing over $d\ge0$ gives the second term of the claimed estimate since $\sum d^2\lambda^d/d!=(\lambda^2+\lambda)e^\lambda$. The triangle inequality and $Q(u)=\sum_{d=0}^k Q_d(k)$ now give the uniform bound.

The disk $|u|<1$ implies $\Re[1/(2-u)]\ge1/3$. For instance, the real-part inequality after clearing $|2-u|^2$ is $2+\Re u-|u|^2\ge0$, which holds since $|u|<1$. Thus $|e^{\lambda g}|\ge e^{\lambda/3}$. The strict finite criterion makes the displayed error smaller than this lower bound. Finally, if $\lambda\le c\log k$ for some $c<3/2$, then $\lambda k/(m-k)=\lambda^2/[k(1-\lambda/k)]=O((\log k)^2/k)$, and the left side of that criterion is $O(k^{2c/3-1}(\log k)^2)$, tending to zero. Taking $c=1/(2/3+\varepsilon)$ gives the announced sufficient dimensions.

The approximation controls a saturation with a growing long side. The scalar $w$ shared by every stage and the small insertion norm $k/m$ enter essentially. It leaves comparable dimensions and nonsaturated sides unresolved. The matching-law interpretation uses the previously derived queue identity from Wästlund's Theorem 8. An official Lean proof of the registered integral theorem is still pending.
