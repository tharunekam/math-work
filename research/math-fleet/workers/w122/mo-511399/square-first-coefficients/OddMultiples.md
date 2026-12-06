# Odd multiples on the dual coefficient curve

Take distinct $x_i=m_i^2-1$ with $2\le m_1<m_2<m_3$. Put $r_i=1/x_i$. For any integral coefficient $B\ge2$, put the point with abscissa $B$ on the rational quadratic twist of the cubic with roots $-r_i$ that has rational ordinate there. Normalize over the reals to $Y^2=\prod(X+r_i)$. If the abscissa $C=x(nP_B)$ at an odd multiple is a positive integer at least two, then $(1+Bx_i)(1+Cx_i)$ is an integer square for each $i$. Indeed the two points have the same class modulo twice the rational group. On the integral monic twist model the three branch differences therefore have the same square classes. The homomorphism follows by evaluating chords and tangents at the three roots. Scaling back to the given variables only changes their products by rational squares.

**Theorem.** This construction yields no pair for $n=3,5,7$, with no bound on the coefficients or inputs. For every odd $3\le n\le301$ it yields no pair on the principal real logarithm branch $\ell(C)=n\ell(B)$. The other real-period branches for the larger multiples remain open.

Define $\ell(X)=\int_X^\infty dt/(2\sqrt{(t+r_1)(t+r_2)(t+r_3)})$ and $\mu=(r_1+r_2+r_3)/3$. The real period is $\Omega=2K(k)/\sqrt{r_1-r_3}$ with $k^2=(r_1-r_2)/(r_1-r_3)$. When $m_1=2$, this squared modulus is at least $5/8$, and $K(k)\ge(\pi/2)(1+k^2/4)$. When $m_1\ge3$, already $\Omega\ge\pi\sqrt8$. Both bounds give $7/\sqrt2<\Omega-1/\sqrt2$. Thus for $n=3,5,7$ the logarithm $n\ell(B)$ cannot be a nonzero period translate of either signed $\ell(C)$, since $\ell(B),\ell(C)\le 1/\sqrt2$. [Complete elliptic integrals](https://dlmf.nist.gov/19.5#E1)

On the principal branch, bounding the three integrated factors by their arithmetic mean gives $(X+\mu)^{-1/2}\le\ell(X)\le X^{-1/2}$. Hence $e=B-n^2C$ is a nonnegative integer at most $n^2\mu$. If $m_1\ge n$, then $\mu\le((n^2-1)^{-1}+2((n+1)^2-1)^{-1})/3<1/n^2$, giving $e=0$. For $u=Cx_1\ge n^2-1$, the squares of $nu+(n-1)/2$ and $nu+(n+1)/2$ strictly enclose $(n^2u+1)(u+1)$.

We may take $2\le m=m_1<n$ and $x=m^2-1$. For $x_j=j^2-1$, bound $e$ by the floor of $n^2(1/x+1/x_{m+1}+1/x_{m+2})/3$. Then $H=n^2-ex-1>0$, because $n^2(1-\mu x)\ge2n^2(1-x/x_{m+1})/3>1$. With $y^2=(1+Cx)(1+(n^2C+e)x)$ we have
\[
            (2n^2Cx+n^2+ex+1)^2-(2ny)^2=H^2 .
\]
The two positive integer factors give all possible $C$ by divisor enumeration, with every output checked by exact squaring. The 31 possibilities for $(n,m,e)$ at $n=3,5,7$ give no admissible coefficients. Through $n=301$ there are 2,221,015 possibilities, producing 25,064 occurrences on 23,311 distinct coefficient pairs.

For fixed $B>C$, the ratio $\ell(C)/\ell(B)$ strictly decreases with any reciprocal root $r_i$. Its logarithmic derivative in $r_i$ is the difference of the negative averages of $1/(2(t+r_i))$ under the positive integrand on $[C,\infty)$ and $[B,\infty)$. The average is strictly greater on the former interval. The ratio therefore increases with either remaining integer index. Sending either index to infinity sets its reciprocal root to zero.

The lower and upper ratios at $(m+1,m+2)$ and $(\infty,\infty)$ bracket $n$ in only 9,385 occurrences. For all of these the ratio at $(512,513)$ strictly exceeds $n$, proving $m_2<512$. All exact second square conditions give 47 possibilities. Only one still brackets $n$ between $(m_2,m_2+1)$ and $(m_2,\infty)$. Its ratio at $(m_2,64)$ exceeds $n$, and all 60 eligible third indices below 64 fail the square condition.

To certify signs, use $\ell(X)=R_F(X+r_1,X+r_2,X+r_3)$. Put each argument in an interval with dyadic denominator $2^{80}$. Carlson duplication sends each argument $a$ to $(a+\lambda)/4$, where $\lambda=\sqrt{ab}+\sqrt{bc}+\sqrt{ca}$. Round all three lower roots and the division downwards. In the upper calculation add six before dividing by four, covering the three root roundings and the ceiling of division. The integral lies between the inverse square roots of the largest and smallest arguments. Comparing those bounds after squaring uses integers alone. All 59,548 signs resolve in at most nine duplications. The second and third index bounds are computed inequalities on the full infinite ranges. [Carlson duplication](https://dlmf.nist.gov/19.26#iii)

    node odd-multiples.mjs
