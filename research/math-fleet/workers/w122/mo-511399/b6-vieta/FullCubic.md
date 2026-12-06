# Every polynomial abscissa of the B6 cubic

For $c=576b^3+432b^2+105b+8$, the polynomial abscissas $x\in\mathbb Q[b]$ of
$$y^2=(8x+1)(bx+1)(cx+1)$$
are precisely $-1/8,\ 0,\ 3,\ 6,\ 72b^2+54b+13$. Hence the generic positive polynomial inputs are exactly 3, 6, and the regular quadratic input. Numerical specializations and inputs defined over extensions of the rational function field can have additional points.

## A uniform degree bound

Fix any positive rational constant $a$. For a nonconstant polynomial solution of $y^2=(ax+1)(bx+1)(cx+1)$, work over the algebraic closure of the constant field. Adjoin square roots
$$u^2=bc(ax+1),\qquad v^2=ac(bx+1),\qquad w^2=ab(cx+1).$$
Their product up to sign is $abc\,y$, so the resulting function field has degree $N\le4$. Denote its nonsingular complete curve by $C$. Let $S_0$ comprise infinity and the roots of $b,c,b-a,c-a,c-b$, altogether at most twelve places. The cover ramifies only above $S_0$. Indeed away from them a root of one of $ax+1,bx+1,cx+1$ cannot also be a root of another, so its multiplicity is even by the original square identity. Put $S$ equal to the inverse image of $S_0$.

The functions $f=(u-v)/(u-w)$ and $1-f=(v-w)/(u-w)$ have all zeros and poles in $S$. This follows from $u^2-v^2=c(b-a)$, $u^2-w^2=b(c-a)$, and $v^2-w^2=a(c-b)$. At one chosen place at infinity select the signs so that $u$ and $v$ have the same leading term and $w$ its negative. If $e$ is the ramification index, the identity $u-v=c(b-a)/(u+v)$ shows that $f$ has a zero of order $e\deg x$. Thus $f$ is nonconstant.

Write $H$ for the degree of the resulting map $C\to\mathbb P^1$. The contribution to ramification over $0,1,\infty$ is at least $3H-|S|$. Riemann–Hurwitz gives $H\le2g(C)-2+|S|$. Applying the same formula to the original degree-$N$ cover, whose ramification is all over $S_0$, identifies this upper bound with $N(|S_0|-2)\le40$. Hence $\deg x\le40$.

## The two-factor square case

PolynomialCover.md classifies the solutions for which $(bx+1)(cx+1)$ is already a square. For $a=8$, only $x=0,3,6$ can also make $8x+1$ a square. More generally no nonconstant member works for any fixed positive rational $a$. A unit shift of magnitude at least three has pole order at least $54-6=48$ on one branch, hence $\deg x\ge44$. For the remaining representatives and shifts it suffices to test whether $P/d$ of even degree with positive leading numerator coefficient $L$ can be shifted and scaled to a square. The polynomial part of $\sqrt{LP}$ fixes every coefficient of a candidate polynomial square root. A positive $a$ requires its square subtracted from $LP$ to be a negative constant. The independent entrypoint arbitrary-first.mjs performs this exact test.

## The remaining twists

Put $Q=b^2+3b/4+35/192$. This quadratic has negative discriminant. The leading coefficient of $(bx+1)(cx+1)$ is a rational square for any nonzero polynomial $x$. Its odd irreducible factors must divide $(b-8)(c-8)$ and its squarefree part must have even degree. Since $c-8=576bQ$, the only nonsplit squarefree parts are $b(b-8),Q,b(b-8)Q$, each monic. Write this part as $\delta$ and the two-factor product as $\delta Y^2$.

As in PolynomialCover.md, $S=2bcx+b+c$ gives
$$S^2-4bc\delta Y^2=(c-b)^2.$$
For every degree $0\le\deg x\le40$, put $h=\deg x+4$ and take the infinity expansion of $\sqrt{4bc\delta}$ with positive leading coefficient. One sign of $Y$ cancels all coefficients of $S-Y\sqrt{4bc\delta}$ from degree $h$ down to degree $7-h$. At each of the three rational roots $r$ of $c-b$, if $\delta(r)$ is a nonsquare in $\mathbb Q$, the conjugate branches have equal vanishing orders so $S(r)=Y(r)=0$. If $\delta(r)$ is a square there are also the two possibilities that one of the conjugate branches vanishes twice. The derivative condition uses $(4bc\delta)'/(2\sqrt{4bc\delta})$ at $r$. All three roots are unramified for these three twists.

This gives $41(9+9+27)=1845$ linear systems. The verifier eliminates a rational system by reduction modulo 1009 only when its coefficient matrix already has full column rank modulo 1009 and its augmented matrix has greater rank. All other systems are solved over the rationals. Exact polynomial multiplication verifies every candidate. The search returns 1837 inconsistent systems and eight candidates. The degree-zero candidate is $-1/8$. The twist $Q$ supplies seven candidates of degrees $2,8,14,20,26,32,38$. Exact division and polynomial square extraction test the remaining condition $(8x+1)/\delta$. Only the degree-two input survives among these seven. Substitution checks all five displayed abscissas, including the zero-product section.
