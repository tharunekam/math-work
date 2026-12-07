# A symmetric integer array satisfying the finite-seed and fixed-distance tests

The graph argument gives a family of constraints indexed by an off-diagonal distance $r\ge1$. If $R(k+1,k+1)/R(k,k)$ tends to $L>2$ along some subsequence, the lower bound predicted for $R(k-r,k+1)/R(k,k)$ along that same subsequence is $(L/2)(1-2/L)^r$. The following integer array explains what would still be needed to derive convergence from this comparison.

## Construction and the exact Pascal inequality

Fix any finite table size $M\ge3$. Write $F(a,b)=\sum_{i\ge0}w_i\binom{a-1}i\binom{b-1}i$ for $a,b\ge1$, where $w_0=w_1=1$ and the remaining positive rational weights decrease. Binomial coefficients outside their natural range vanish, so every sum is finite. Set $T(a,b)=\lceil F(a,b)\rceil$. Both arrays are symmetric and increase in each argument. Their first two rows are exactly $1$ and $b$. The linear contribution $(a-1)(b-1)$ shows that increasing $a$ by one adds at least $b-1$, with the analogous result for $b$.

For $a,b\ge2$, Pascal's identity in each coordinate gives the exact defect
\[
 F(a,b)-F(a-1,b)-F(a,b-1)
 =\sum_{i\ge0}(w_{i+1}-w_i)\binom{a-2}i\binom{b-2}i\le0.
\]
Taking ceilings preserves this upper recurrence.

## Fitting a finite square of the actual Ramsey table

Put $L(a,b)=1+(a-1)(b-1)$ and $E(a,b)=R(a,b)-L(a,b)$. A red complete join of an $(a,b)$-avoider with $b-1$ new vertices having blue internal edges shows $R(a+1,b)\ge R(a,b)+b-1$. Interchanging colors gives the other coordinate. Thus $E$ is nonnegative and coordinatewise nondecreasing. Since the five-cycle avoids both triangles, $E(3,3)\ge1$, and $E(a,b)\ge1$ for all $a,b\ge3$.

Take $w_2>0$ so small that $\sum_{i\ge2}w_i\binom{a-1}i\binom{b-1}i\le1$ on the prescribed finite square. Define
\[
 H(a,b)=\max\{T(a,b),\,L(a,b)+E(\min(a,M),\min(b,M))\}.
\]
On the square, $H=R$, including both axes. The second term satisfies the Pascal upper bound there because it equals $R$. Outside the square its clipped excess agrees with its value at least at one parent and is nonnegative at the other. The baseline $L$ satisfies Pascal with slack $(a-2)(b-2)$. The maximum of two Pascal subsolutions is a Pascal subsolution. Both terms satisfy the additive coordinate lower bounds, which their maximum preserves. The protected finite excess is bounded by a constant depending on $M$.

## Two distinct diagonal limits

After $w_2$, use successive long blocks in which $w_{i+1}/w_i$ equals $1/4$ or $1/16$, alternating. For example let block endpoints $N_1=4$ and $N_{j+1}=N_j^2$. At $n=N_j$ write $\lambda$ for the final block ratio. For every $i\le n$, $w_i/\lambda^i$ is bounded above and below by $\exp(\pm C(N_{j-1}+1))$, with one fixed $C$. For comparison rows,
\[
 \frac{(1+\sqrt\lambda)^{2n}}{n+1}
 \le\sum_{i=0}^{n}\lambda^i\binom ni^2
 \le(1+\sqrt\lambda)^{2n}.
\]
The lower bound is Cauchy–Schwarz, and the upper bound keeps the nonnegative terms in the square of the binomial sum. Since $N_{j-1}/N_j\to0$, the diagonal $H(n+1,n+1)^{1/(n+1)}$ tends to $9/4$ at the ends of the $1/4$ blocks and $25/16$ at the ends of the $1/16$ blocks. Global comparison with constant multiples of $(1/16)^i$ and $(1/4)^i$ gives these as the exact liminf and limsup. The ceiling and bounded clipped excess do not affect them.

## Every fixed-distance jump test

Write $n=k-1$ and fix $1\le r\le n$. For $0\le i\le n$ define
\[
 P_i=\binom ni^2,\qquad g_i=\frac{\binom{n-r}i\binom{n+1}i}{P_i}.
\]
The sequence $g_i$ decreases. On its positive support its successive ratio is $(n-r-i)(n+1-i)/(n-i)^2\le1$, and later terms vanish. Because $w_i$ also decreases, summing the nonnegative terms $P_iP_j(w_i-w_j)(g_i-g_j)$ yields
\[
 \frac{F(k-r,k+1)}{F(k,k)}
 \ge \frac{\sum_iP_i g_i}{\sum_iP_i}
 =\frac{\binom{2n+1-r}{n-r}}{\binom{2n}{n}}
 \longrightarrow 2^{1-r}.
\]
The equality is Vandermonde and the limit cancels finitely many factorial factors. Both diagonal and nearby values grow exponentially, so ceilings and the polynomial-size clipped correction do not change this lower asymptotic comparison.

Finally, $(x+y)^2\le2(x^2+y^2)$ on the Pascal recursion, followed by $w_{i+1}\le w_i$, gives $F(k+1,k+1)\le4F(k,k)$. Thus the upper limit of any diagonal jump ratios in the array is at most four. For $2<L\le4$, the function $c\mapsto c(1-1/c)^r$ is increasing on $c\ge1$, so $(L/2)(1-2/L)^r\le2^{1-r}$. The array meets every fixed-distance asymptotic comparison above, matches any prescribed finite square, and has a nonconvergent normalized diagonal.

This witnesses insufficiency of these particular numerical constraints. The array is an abstract construction and supplies no two-color graph with these Ramsey numbers. Its third row grows quadratically for fixed $w_2>0$, so the construction does not satisfy the sharper known logarithmic estimates on that row.
