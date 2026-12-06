# A 79-fold index gap for equal square classes

Let $0<A<B$ be integers such that $1+A^2$ and $1+B^2$ have the same squarefree part. In the corresponding negative Pell tower write $A=H_m(X)$ and $B=H_n(X)$ for odd $m<n$, with $\alpha=X+\sqrt{X^2+1}$ and $H_j=(\alpha^j+(-1)^j\alpha^{-j})/2$. If $1+AB$ is a square, then **$n>79m$**. The base $X$, the field, and the two heights are unrestricted. This strengthens the [previous 47-fold gap](EqualClassIndexGap.md) on the equal-class branch of the [symmetric seed problem](WeightedConstants.md).

There is also an explicit bound for every odd multiplier of the form $n/m=4J-1$. For all $J\ge1$, any square requires
$$(A+\sqrt{A^2+1})^2\le6D_J,\qquad D_J=2^{2J-s_2(J)},$$
where $s_2(J)$ is the number of ones in the binary expansion of $J$. This implies $n/m\ge4\log_2(A+\sqrt{A^2+1})-1-2\log_2 3$ on those multipliers.

## Integer trace approximation

Set $u=(m+n)/2$, $u=2Jm+w$ with $0\le w<2m$, $s=\alpha^u$ and $\rho=\alpha^{-2m}$. Write $\sqrt{1-z}=1-\sum_{i\ge1}c_i z^i$, so $c_i=\mathrm{Catalan}(i-1)/2^{2i-1}$ and the positive $c_i$ decrease with sum one. The least common denominator of the first $J$ coefficients is $D=D_J$. Indeed $v_2(\mathrm{Catalan}(j-1))=s_2(j)-1$, by the factorial valuation formula. The reduced denominator exponent $2j-s_2(j)$ increases strictly at each positive $j$. In particular $Dc_J$ is odd and all earlier $Dc_i$ are even.

Put $Q=2\sqrt{1+AB}$ and $P=s(1-\sum_{i=1}^J c_i\rho^i)$. Direct multiplication gives
$$0<Q-s\sqrt{1-\rho}<3/s.$$
The extra summand in $Q^2$ is $4-\alpha^{m-n}+s^{-2}$ and lies between zero and four. The denominator in the difference of the two roots exceeds $2s\sqrt{1-\rho}$.

If $w=0$, replace every positive power $\alpha^j$ in $DP$ by its integral trace $\alpha^j+(-1)^j\alpha^{-j}$ and retain the constant $-Dc_J$ once. The resulting integer $Z$ is odd since all the traces are even. The sum of the conjugate errors is at most $2D\rho$, the Taylor tail is at most $D\rho$, and the error from $Q$ is less than $3D\rho$. Thus $|DQ-Z|<6D\rho$. A square makes $DQ$ even. This proves $\alpha^{2m}\le6D$, including the stated bound for all multipliers $4J-1$.

For $w>0$ every power in $DP$ is positive. Replace them all by traces and call the integer $Z$. Suppose $X>10000$ and $47m<n\le79m$. Here $12\le J\le19$ when $w>0$, and the coefficient checks give $c_J\ge5/(20000)^2$ and $c_{J+1}\ge3/(20000)^2$. With $a=Dc_J$, the conjugate error is at most $D(c_J+2\rho)\alpha^{-w}$. The Taylor tail is at most $D(c_{J+1}+\rho)\alpha^{-(2m-w)}$, and $3D/s\le3D\rho\alpha^{-w}$. Adding these bounds yields
$$|DQ-Z|<2a(\alpha^{-w}+\alpha^{-(2m-w)})\le4a\alpha^{-\min(w,2m-w)}.$$

The two integers cannot coincide at a square. If $u$ is even or $X$ is odd, all the traces occurring in $Z$ are twice an odd integer. This follows from $H_{j+1}=2XH_j+H_{j-1}$ modulo two. The last coefficient is odd, so $Z\equiv2\pmod4$, whereas $DQ$ is divisible by four. Otherwise $u$ is odd and $X$ is even. Then $Z>DP$ since $c_1>\rho$. Also $P>Q$ since $c_{J+1}s^2\rho^{J+1}=c_{J+1}\alpha^{2((J-1)m+w)}>3$. Thus any possible square in this case requires
$$ (2X)^{\min(w,2m-w)}<4Dc_J.$$

## Exhausting the finite band

The earlier trace and norm proof also imposes $\alpha^m\le48D_{20}^2$ throughout this band, and $\alpha\le6D_{20}$ when $m=1$. Its coefficient inequalities are checked again through index 20. The [independent all-index result](EqualClassEntireTowers.md) excludes each $2\le X\le10000$. At $X=1$ direct integer square roots cover all 26,896 remaining index pairs. At larger $X$ the new bounds and the earlier global bound leave just the following ranges for modular checking. Each range starts at 1, so the counts also include the smaller parameters it crosses.

| Smaller index | Ranges | Largest base $X$ | Parameter checks |
|---:|---:|---:|---:|
| 1 | 14 | 238,819,350 | 425,591,075 |
| 3 | 18 | 76,820,472 | 419,204,166 |
| 5 | 18 | 40,820 | 674,974 |

A square must be a quadratic residue at every prime tested. Two implementations checked all 845,470,215 index–parameter cases in those 50 ranges. The original recurrence with 32-entry bit masks and an independent doubling recurrence with a Chinese remainder wheel agreed that zero cases survive the primes through 251. This completes the band above the earlier 47-fold gap.

The [verifier](verify-equal-class-ratio79.mjs) checks the rational bounds, compares both trace recurrences on controls and recomputes the square-root and modular tests. Its counts are preserved in the [receipt](equal-class-ratio79.json).
