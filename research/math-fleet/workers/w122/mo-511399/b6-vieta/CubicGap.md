# Two-factor square inputs below the next half-integral power

Let $q=4b+1$, $c=576b^3+432b^2+105b+8$, and $F=(bx+1)(cx+1)$. Fix $\epsilon>0$. For all sufficiently large positive integers $b$, any positive integral $x\le q^{7/2-\epsilon}$ making $F$ square belongs to the following list.

| Degree | Inputs |
| --- | --- |
| 0 | $3,\ 6$ |
| 1 | $6q+4$ |
| 2 | $36q^2-12q+4$ |
| 3 | $36q^3-3q+3,\ 108q^3-36q^2-21q+4$ |

All six entries give squares identically. In particular the first cubic is $4(c+1)$, with $bx+1=(48b^2+18b+1)^2$ and $cx+1=(2c+1)^2$. The two-factor condition alone does not imply that the full triple product is square.

## The two index reductions

The earlier QuadraticGap.md handles $16x\le q^2$. Assume $16x>q^2$, write $Y=\sqrt F$, and put $H=(48b^2+18b+1)x+6q+3$. The preceding gap proof gives $H>2Y$ and
$$H^2-4F=qx^2-(13q+1)x+(6q+3)^2-4.$$
Use the integers
$$n=H-2Y,\qquad k=(6q-3)n+13-x,\qquad r=kq-n.$$
Expanding the identity for $H^2-4F$ gives
$$r+1=\frac{(6q+3-n)^2-4}{x},$$
$$0=Aq^2+Bq+D,\qquad
 A=6kr-k^2+18k-36,\quad B=(3-r)k-6r^2-18r-36,\quad D=(r+1)(2r-k+8).$$
For large $q$, $H\ge2q^2x$. Consequently $1\le n\le x/(2q)+25/x$. Also $r\ge-1$, since $x>4$, hence $k=(n+r)/q\ge0$. The definition of $k$ implies $n\ge(x-13)/(6q)$.

If an infinite counterexample sequence existed, take a subsequence on which $U=x/q^2$ is bounded or tends to infinity. In the bounded case $r,k$ are bounded because $U>1/16$. On a further subsequence they are constant, hence $A=B=D=0$. If $r=-1$, $B=0$ gives $k=6$. Otherwise $D=0$ gives $k=2r+8$, and $B=-4(2r+3)(r+1)$ again forces $r=-1$. The result is the stated quadratic input.

Assume $U$ tends to infinity. The inequalities for $n$ give $n\asymp x/q$ and $n/q\to\infty$. The displayed formulas now give $r\asymp U$ and $k\asymp U$. Define $l=6r-k+18$, so $A=kl-36$. The estimates for $B$ and $D$ give $l=O(1/U+U/q)$. If $U/q$ tends to zero on a subsequence then $l=0$ there eventually. Substitution of $k=6r+18$ yields $A=-36$, $B=18-12r^2-18r$ and $D=-(r+1)(4r+10)$, impossible for growing $r$.

We may now take a subsequence on which $U/q$ is bounded below by a positive constant. Substitution of $k=6r+18-l$ gives
$$0=(6lr+18l-l^2-36)q^2+[-12r^2+(l-18)r+18-3l]q+(r+1)(l-4r-10).$$
Set $m=2r-lq$. Moving the quadratic terms in $r$ to the other side and dividing by $6qr$ bounds $m$ by a constant multiple of
$$r/q+|l|+1+(l^2+1)q/r=O(1+U/q).$$
Both $l$ and $m$ are therefore $O(1+x/q^3)$. After substitution, four times the last identity reads $A'q^2+B'q+D'=0$ with
$$A'=-6(2lm-6l+l^2+24),$$
$$B'=-12m^2-6lm-36m+2l^2-40l+72,\qquad D'=2(m+2)(l-2m-10).$$
Our height assumption gives $|A'|,|B'|,|D'|=o(q)$, so reduction modulo $q$ twice gives $A'=B'=D'=0$. For $m=-2$, the first two equations reduce to $(l-4)(l-6)=0$ and $(l-6)(l-8)=0$. Otherwise $l=2m+10$ and the first equation gives $(m+2)(m+4)=0$. Thus $(l,m)$ is either $(6,-2)$ or $(2,-4)$. Back-substitution gives precisely the two listed cubics. This contradicts the existence of an infinite counterexample sequence.

The six polynomial identities are independently checked coefficient by coefficient in polynomial-cover.mjs. At the full triple $(5,8,83333)$, the new cubic specializes to input 333336. The separate complete fixed-curve calculation gives exactly the four positive inputs 3,6,2083,333336.
