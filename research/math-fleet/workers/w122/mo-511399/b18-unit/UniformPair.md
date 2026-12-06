# Polynomial two-factor abscissas for every rational Chebyshev parameter

Let $B\in\mathbb Q$, $B\notin\{0,\pm2\}$. Write $D=B^2-4$, $M=BD/8$, $t=B+Mb$ and $c=8+3(B^2-1)b+3BM b^2+M^2 b^3$. Put $u=B(B-2)/8$, $H=D/8$, $v=B(B+2)/8$. If $B\notin\{\pm6,\pm18\}$, every $x\in\mathbb Q[b]$ with $(bx+1)(cx+1)$ a square in $\mathbb Q(b)$ belongs to $\{0,u,v\}$. The identities $cu+1=(bu+1)(t-1)^2$ and $cv+1=(bv+1)(t+1)^2$ verify both nonzero solutions. The theorem allows either sign of $B$ and places no sign or height restriction on $x$.

Together with the B6 catalog in ../b6-vieta/PolynomialCover.md and the B18 catalog in Families.md, this determines the polynomial pair-square abscissas at every nondegenerate rational parameter. The polynomial $c$ is invariant under $B\mapsto-B$, which interchanges $u,v$. The excluded degeneracies $0,\pm2$ have $M=0$.

## Three finite norm supports

Put $K=BD$. The elliptic quartic $y^2=(t-B)(t^3-3t-B)=M^2bc$ maps to
$$Y^2=X^3+3(B^2-1)X^2+3BKX+K^2,\quad X=K/(t-B),\quad Y=Ky/(t-B)^2.$$
The two infinities correspond to $P=(0,K)$ and $-P$. At the three roots of $c-b$ one has $t=-2,0,2$, respectively, and $y=\pm(t-B)$. On $Y=X$ these points are $R_-=(2B-B^2,2B-B^2)$, $T=(4-B^2,4-B^2)$ and $R_+=(-2B-B^2,-2B-B^2)$. Their conjugates are their negatives. At $T$ the tangent has slope three and $2T=-T$, so $T$ has exact order three. The lines joining $T$ to $P$ and $-P$ have slopes $B+1,1-B$, and the group law gives $R_-=T+P$, $R_+=T-P$. Twelve exact polynomial identities checking these statements are in uniform-pair.mjs. By the rational torsion classification in ../b6-vieta/RationalParameterTorsion.md, $P$ has infinite order for the stated parameters.

## Divisor of a putative solution

Choose $Y_0\in\mathbb Q[b]$ with $(bx+1)(cx+1)=Y_0^2$. The square root of a polynomial in the rational function field is itself polynomial. On the quartic write
$$f=2bcx+b+c+(2/M)yY_0,\qquad f\bar f=(c-b)^2.$$
Both norm factors are regular at finite places. The finite zeros of $f$ are among the six support points above. At the points on $Y=X$ write the vanishing orders $1+s_-,1+s_0,1+s_+$, with $s_i\in\{-1,0,1\}$. At each conjugate the order is $1-s_i$, since every root of $c-b$ is simple and unramified. For $x\ne0$ set $h=\deg x+4$. The pole orders at infinity are $h,6-h$, allowing the latter to be negative. Indeed the trace has degree $h$ and the norm degree six, and for $h\ge4$ the two leading terms separate between the two branches. Choose the sign of $Y_0$ so the order $h$ is at $P$.

Adding the points in this principal divisor by the elliptic group law gives
$$2(3-h+s_--s_+)P+2(s_-+s_0+s_+)T=0.$$
Infinite order of $P$ implies $h=3+s_--s_+\le5$. For a nonconstant $x$ this forces $h=5$, $s_-=1$, $s_+=-1$. The order of $T$ then forces $s_0=0$. Both norm factors vanish at $t=0$, where $b=c=-1/H$. Taking their sum gives $x(-1/H)=H$.

## Remaining constants and lines

For a nonzero constant $x$, the simple root $-1/x$ of $bx+1$ must also be a root of $cx+1$. This leaves $x=u,H,v$. The pair product at $H$ is $(bH+1)^2(t^2-3)$, and $t^2-3$ has two simple roots.

For a linear $x$, the quadratic $bx+1$ has root $-1/H$. If that root is double the polynomial is $(Hb+1)^2$ from its constant coefficient one. Otherwise its other simple root must also occur in $cx+1$, hence is $-1/u$ or $-1/v$. Thus $x=HRb+H+R$ for $R=H,u,v$. Write its pair product as $F=\sum F_i b^i$. Choose the candidate square root's leading coefficient $g=MHR$. Successively comparing $F_5,F_4,F_3$ fixes the remaining three coefficients of the cubic square root. Comparing the constant, linear and quadratic coefficients now gives three residual rational functions of $B$. Their numerator gcds are $1,B+6,B-6$ for $R=H,u,v$, respectively, by exact polynomial arithmetic in the verifier. The only possible denominators in this comparison come from $g$ and nonzero rational constants. This excludes all lines on the nontorsion fibers.

For an arbitrary positive rational reference coefficient $a$, scaling the coefficients by $8/a$ and the input by $a/8$ gives exactly the reference-eight model. The original solutions are therefore $0,B(B-2)/a,B(B+2)/a$. The proof concerns pair-square abscissas; a full triple product can also be square when the pair product has nontrivial squarefree part.

A separate search with quadratic-collisions.mjs checked all positive-leading rational quadratic full-product formulas at 133 rational parameters. It covered all integers from 3 to 65 and all reduced rational B=p/q>2 with 2≤q≤5 and p≤35. Exactly the regular mark occurred throughout, with the additional previously classified quadratic at B=6 and B=18. quadratic-parameter-census.json records the finite parameter range; the formulas at each tested parameter have unrestricted rational coefficients.
