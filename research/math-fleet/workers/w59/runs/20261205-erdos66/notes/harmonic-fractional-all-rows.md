# A rational fractional solution on every integer row

For nonnegative coefficients $u_i$ write $Q_u(n)=\sum_{i=0}^n u_i u_{n-i}$. There is one explicit sequence of rational numbers $0\le t_i\le1$ such that, for every $n\ge64$,
$$
2\log_2(n+1)\le Q_t(n)<2\log_2(n+1)+2.
$$
In particular the same fractional vector satisfies the registered dyadic envelope at every finite horizon. Its row difference from $2\log_2(n+1)$ even tends to $(2/\log 2)\gamma$, where $\gamma$ is Euler's constant. The construction gives fractional membership. Obtaining Boolean membership with sublogarithmic row error is the outstanding requirement for Erdős 66.

## An exact harmonic square root

Let $b_n=1/[n(n+1)]$ for $n\ge1$ and $B(z)=\sum_{n\ge1}b_nz^n$. Define $Q(z)=1-\sqrt{1-B(z)}=\sum_{n\ge1}q_nz^n$. The expansion of $1-\sqrt{1-w}$ has nonnegative coefficients, and $\sum b_n=1$. Thus $q_n\ge0$ and, by monotone convergence as $z\uparrow1$, $\sum q_n=1$. Define $p_0=1$ and $p_n=1-\sum_{j=1}^n q_j$. The sequence decreases to zero. Its coefficients are rational because
$$
2q_n=b_n+\sum_{i=1}^{n-1}q_iq_{n-i}.
$$
For $0<z<1$,
$$
 B(z)=1+\frac{(1-z)\log(1-z)}{z},\qquad
 P(z)=\sum_{n\ge0}p_nz^n=\frac{1-Q(z)}{1-z}.
$$
Squaring gives $P(z)^2=-\log(1-z)/[z(1-z)]$. Coefficient extraction proves $Q_p(n)=H_{n+1}$ on **every** row, where $H_m=\sum_{j=1}^m1/j$. This nonnegative square root is unique, since its constant coefficient is one and the successive row equations determine $2p_n$ recursively. In particular $p_1=3/4$, $p_2=61/96$, and $p_3=217/384$.

## Scaling and clipping

Put $c=2/\log 2$, $s=\sqrt c$ and $u_i=\min(1,sp_i)$. The inequalities $69/100<\log2<7/10$ follow from $\log2=2\sum_{j\ge0}(1/3)^{2j+1}/(2j+1)$. For the lower bound take the first two terms. For the upper bound bound each denominator after the first by three from below and sum the geometric series. Thus $c<3$, $c>20/7$ and $s<7/4$.

Only indices $0,1,2$ can be clipped since $(7/4)p_3<1$. Their total loss $D=\sum_i(sp_i-u_i)$ is at most $(7/4)(1+3/4+61/96)-3=451/384<6/5$. Here each of the three upper comparison values $(7/4)p_i-1$ is positive. Monotonicity and $Q_p(j)=H_{j+1}$ give $p_j^2\le H_{j+1}/(j+1)$. This last average decreases with $j$, and $H_{63}\le1+\log63<1+6(7/10)<63(3/10)^2$. Hence $p_j<3/10$ for all $j\ge62$.

For $n\ge64$, no two clipped indices can sum to $n$. Expanding the convolution gives
$$
 0\le cH_{n+1}-Q_u(n)
 =2\sum_{j=0}^2(sp_j-u_j)sp_{n-j}
 <2(6/5)(7/4)(3/10)=63/50.
$$

## Rationalization and uniform bounds

Let $D_i=16(i+1)(i+2)$ and $t_i=\lfloor D_i u_i\rfloor/D_i$. Then $0\le t_i\le u_i\le1$ and $\sum_i(u_i-t_i)\le1/16$. Expanding $u_i u_j-t_i t_j=(u_i-t_i)u_j+t_i(u_j-t_j)$ gives a uniform loss of at most $1/8$ in every row.

For $m=n+1\ge65$, integration between successive integers gives $H_m-\log m\ge H_7-\log8>69/140$. On the other side, $H_m-\log m$ is decreasing and $H_8-\log8<761/280-3(69/100)<2/3$. Consequently
$$
 Q_t(n)-c\log(n+1)>\frac{69}{49}-\frac{63}{50}-\frac18=\frac{227}{9800}>0,
 \qquad
 Q_t(n)-c\log(n+1)<3(2/3)=2 .
$$
The exact dyadic radius at $k=\lfloor\log_2(n+1)\rfloor\ge6$ is $2(\lfloor\sqrt{k-1}\rfloor+1)\ge6$. The preceding interval is contained in that envelope.

Finally $sp-t$ is summable and $sp,t$ both tend to zero. Convolution of a summable sequence with a bounded sequence tending to zero also tends to zero, by splitting off a finite prefix. Applying this to $(sp-t)*(sp)+t*(sp-t)$ gives $Q_t(n)=cH_{n+1}+o(1)$ and the asserted limiting constant.

## A smaller denominator for the dyadic envelope

There is also an all-row construction with denominator at most $32\lceil\sqrt{i+1}\rceil$ at coordinate $i$. Use the same downward rounding with these new denominators. From $p_j\le\sqrt{(1+\log(j+1))/(j+1)}$, its additional row loss is at most
$$
\frac{2s}{32}\sqrt{1+\log(n+1)}
\sum_{i=0}^n\frac{1}{\sqrt{(i+1)(n-i+1)}}\le\frac12\sqrt{1+\log(n+1)}\le\sqrt{k}.
$$
For the sum bound of four, split at the midpoint, bound the larger denominator factor below by $\sqrt{(n+2)/2}$, and use $\sum_{j=1}^M j^{-1/2}\le2\sqrt M$ on each half. The coefficient bound uses $s<7/4$. The last inequality uses $\log(n+1)<(k+1)\log2$ and $k\ge6$. Since the clipped sequence itself lies above $2\log_2(n+1)$, the smaller-denominator sequence stays above $2k-\sqrt k$ and below $2k+4$. Both bounds are inside the registered envelope. The sharper additive two-unit conclusion above uses the quadratic denominators.

The [executable companion](../search/verify_harmonic_fractional.py) computes rational coefficients using the triangular recurrence and certifies the square and rounded rows over a finite interval. The power-series argument proves the all-row assertion. An independent Bernoulli sample has an extra diagonal mean term on even rows and need not retain these bounds.
