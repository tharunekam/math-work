# Sharp uniform oscillation for the balanced base-four construction

Let $U$ have base-four digits in $\{0,1\}$, $V=2U$, $X=U+D$, $Y=V+E$, and $A=X\cup Y$. The shifts in $D,E$ have the form $2\cdot4^k,4^k$, respectively, with each exponent used at most once in each set. Suppose the numbers of eligible exponents $0\le k<m$, divided by $\sqrt m$, tend to $a,b>0$. Put $C_A(N)=\#\{(i,j)\in A^2:i+j<N\}$. Then
$$
 \frac{\limsup_{N\to\infty} C_A(N)/(N\log_4N)}
      {\liminf_{N\to\infty} C_A(N)/(N\log_4N)}
 \ \ge\ 1+\frac{23}{85+68\sqrt2}.
$$
Equality holds whenever $b=\sqrt2\,a$. Such rates are possible even with both exponent sets confined to the squares, by retaining a proportion $1/\sqrt2$ of the square exponents in $D$ and all of them in $E$.

## Uniform profile

Let $F$ be the distribution function of $Z=\sum_{j\ge1}L_j4^{-j}$, where the $L_j$ are independent, with probabilities $1/4,1/2,1/4$ for $0,1,2$. Extend $F$ by zero below 0 and by one above $2/3$. It is continuous since an $m$-digit cylinder has mass at most $2^{-m}$, and distinct cylinders have disjoint convex hulls. Define $u(t)=F(t)+2F(t-1)+F(t-2)=4F(t/4)$.

Uniformly in $1\le t\le4$, if $M=4^m$ and $N=\lfloor tM\rfloor$, then
$$
 \frac{C_A(N)}{Nm}
 =2ab+\frac{a^2u(t)+b^2u(t/2)}{t}+o(1).
$$
For $U+U$, the contribution of the lower $m$ digits, divided by $M$, has the finite-digit law of $Z$. Its omitted tail is at most $2/(3M)$, so its distribution functions converge uniformly by continuity of $F$. The digit at position $m$ supplies the multiplicities $1,2,1$. Higher digits do not enter below $4M$. Doubling every word replaces $t$ by $t/2$. Mixed unshifted rows have coefficient one.

To control self-translations uniformly, fix an integer $L$, retain only exponents $k\le m-L$, and let $m\to\infty$. The discarded indices number $O(L+1)$ in each shift set. All pairs containing one of them contribute $O((L+1)\sqrt m\,M)$. A retained translation moves $t$ by at most $4^{1-L}$. Uniform convergence and uniform continuity of the unshifted cumulative profile bound its error per pair by $M(\omega(4^{1-L})+o(1))$, for a modulus of continuity $\omega$. Divide by $Mm$, then let $L\to\infty$. The mixed-translation loss summed over all pairs is $O(M\sqrt m)$ by the geometric sum of the shifts. Finally $X\cap Y=D+E$ has $O(m)$ elements below $4M$, and $X\cup Y$ has $O(2^m\sqrt m)$; the resulting union-count correction is $o(Mm)$. This also controls the integer rounding of $tM$. Since $\log_4 N=m+O(1)$ and every fixed phase admits an integer subsequence, the normalized limsup and liminf are exactly the profile maximum and minimum.

## Four phases and the uniform bound

Write $S=a^2+b^2/2$. After subtracting $2ab$, the two low phases $1,2$ have values $a^2+3b^2/4$ and $3a^2/2+b^2/2$. The two high phases $17/12,17/6$ have values $(30a^2+12b^2)/17$ and $(24a^2+15b^2)/17$. For the high values, $F(5/12)=3/4$ since $5/12=(1+2/3)/4$ is the right endpoint of the first-digit-one cylinder. The two averages are $5S/4$ and $27S/17$. Consequently the absolute oscillation is at least $23S/68$ and the ratio of extrema is at least
$$
 \frac{2ab+27S/17}{2ab+5S/4}
 \ \ge\ 1+\frac{23}{85+68\sqrt2},
$$
using $S\ge\sqrt2\,ab$.

## Exact extrema at the minimizing weights

For $b=\sqrt2\,a$, the self part in units of $a^2$ is $g(t)=[u(t)+2u(t/2)]/t$. The identity $u(2t)=4u(t/2)$ for $1\le t\le2$ gives $g(2t)=g(t)$. It suffices to use $1\le t\le2$.

The digit map $0,1,2,3\mapsto0,1,1,2$ sends independent uniform base-four digits to the law of $Z$ and decreases every digit. Thus $F(x)\ge x$ for $0\le x\le1$. If $s=t-1\le1/3$, the first-digit recurrence gives
$$
 t g(t)=5/2+2F(s)+F(2s)/2\ge (5/2)t.
$$
For $1/3\le s\le2/3$, $tg(t)=3+2F(s)\ge3+2s\ge(5/2)t$. For $2/3\le s\le1$, $tg(t)=5$. The minimum is $5/2$, attained at $t=1,2$.

For $\lambda\ge0$ put $H(\lambda)=\max_{0\le x\le2/3}(F(x)-\lambda x)$. The gaps in the support have constant $F$, so the maximum occurs on the support. On its three first-digit pieces the objectives have maxima $H(\lambda)/4,\ (1-\lambda)/4+H(\lambda/2)/2,\ 3/4-\lambda/2+H(\lambda)/4$. Solving this scalar maximum equation yields
$$
 H(\lambda)=\max\left\{0,\ 1-2\lambda/3,\ (1-\lambda)/4+H(\lambda/2)/2\right\}.
$$
Reflection of the digit law gives $F(2/3-x)=1-F(x)$. Together with $F(x)\ge x$, this gives $H(\lambda)=1-2\lambda/3$ for $0\le\lambda\le1$. At $\lambda=27/17$ the recurrence gives $H=3/34$. Since $F(x)=1$ above $2/3$, the bound $F(x)\le 3/34+27x/17$ extends through $x=1$. Therefore
$$
 t g(t)\le3+2F(t-1)\le(54/17)t.
$$
At $t=17/12$, $F(t-1)=3/4$ and $F(t/2)=1$, so the maximum is $54/17$. The low and high phase averages are then the actual extrema of the full profile. This establishes sharpness.
