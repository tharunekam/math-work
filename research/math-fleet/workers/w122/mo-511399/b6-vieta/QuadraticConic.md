# Integral sections on the quadratic Pell conic

Let $L=4608b^2+1920b+225$, $s^2=L$ and $c=576b^3+432b^2+105b+8$. The abscissas $x$ regular on this affine conic and satisfying $y^2=(8x+1)(bx+1)(cx+1)$ over its rational function field are exactly
$$-1/8,\quad0,\quad3,\quad6,\quad576b^2+240b+28,\quad72b^2+54b+13.$$
On its infinite positive integral parameter sequence this gives four distinct positive regular inputs. As in the companion linear family, other fixed rational sections take positive integral values on at most finitely many allowed parameters.

## Pole orders and eight squareclasses

The conic is smooth, rational, and has two conjugate geometric infinities. Its regular functions have unique form $x=A(b)+sB(b)$ for $A,B\in\mathbb Q[b]$. For nonconstant $x$ its pole order at either infinity equals $n=\max(\deg A,1+\deg B)$. Its two leading terms cannot cancel against one another because $\sqrt{4608}=48\sqrt2$ is irrational. Applying the three-point Riemann–Hurwitz argument of FullCubic.md over this genus-zero base gives $n\le4(24-2)=88$. The special places on the $b$-line have at most 24 inverse images, and $b$ has simple poles at both infinities.

Parametrize the conic by $b=P/R$, where $P=1920t^2-30t$, $R=1-4608t^2$ and $s=(-15+1920t-69120t^2)/R$. Equivalently $t=b/(s-15)$. The only zeros relevant to the odd part of $F=(bx+1)(cx+1)$ above the affine $b$-line lie above $b=0$, $b=8$ or $Q=b^2+3b/4+35/192=0$. Above $b=0$ there are two rational points; above $b=8$ there is one degree-two point since $L(8)=310497$ is not a square. The pullback of $Q$ is irreducible quartic, since $L$ at its roots takes the values $-39\pm128\sqrt{-6}$, of nonsquare norm 99825. These residual factors occur with multiplicity one. At $t=\infty$ the value $b=-5/12$ is ordinary and the order of $F$ is even. Therefore the two linear factors of $P$ occur together or neither does.

At a root of $R$, $F$ has leading square $576b^4x^2$ for any nonzero regular $x$, constants included. Write its tentative squarefree part in $t$ as a rational constant times
$$P^i(P-8R)^j[R^2 Q(P/R)]^\ell,$$
with exponents zero or one. The order at $R$ is even, so $R$ itself contributes no squarefree factor. In the residue field $\mathbb Q(\sqrt2)$ the displayed product equals $P^m$ for $m=i+j+2\ell$. There $P=5/12\pm5\sqrt2/16$ has negative norm $-25/1152$. Its odd powers cannot be squares times a rational constant. Thus $m$ is even. The constant must itself be a square in $\mathbb Q(\sqrt2)$, giving precisely rational squareclasses 1 and 2. Passing back to $b$, the eight possibilities are
$$\delta=\kappa\delta_0,\qquad \kappa\in\{1,2\},\quad
\delta_0\in\{1,b(b-8),Q,b(b-8)Q\}.$$
Any rational $Y$ with $F=\delta Y^2$ is regular on this smooth affine conic. Indeed the odd finite factors of $\delta$ occur exactly once, so $Y$ has no affine pole. The case $x=0$ is direct.

## Exact norm systems at the two infinities

Write $S=2bcx+b+c=S_A+sS_B$ and $Y=C+sD$ using rational polynomials. The norm is $S^2-4bc\delta Y^2=(c-b)^2$. At the chosen infinity use rational Laurent series $J=\sqrt{L/2}$ and $T=\sqrt{4bc\delta_0}$ with positive leading coefficients, and write $s=\sqrt2J$. Put $h=n+4$, $w=\deg T$. The maximal degrees of $A,B,C,D$ are $h-4,h-5,h-w,h-w-1$ respectively. Choose the sign of $Y$ so the conjugate vanishes to order at least $h-6$ there.

For $\kappa=1$, this amounts to cancellation in $S_A-TC$ and $S_B-TD$ through powers $7-h$ and $6-h$ respectively. For $\kappa=2$ the two expressions are $S_A-2JTD$ and $S_B-(T/J)C$, with the same cutoffs. The rational and $\sqrt2$-parts must each vanish. The three roots $r=-1/4,-1/6,-1/3$ of $c-b$ have residue fields $\mathbb Q(\sqrt{33}),\mathbb Q(\sqrt{33}),\mathbb Q(\sqrt{97})$. Impose both simple branch conditions or a value-and-derivative double branch condition as in LinearPullback.md. The derivative of $s$ at $r$ is $L'(r)/(2s)$. All equations are rational and linear.

All 9,968 systems for $0\le n\le88$ have full column rank modulo 1009. Of these 9,819 have larger augmented rank. Exact rational reconstruction for the remaining 149 systems and polynomial multiplication give 149 valid norm candidates, each with $B=0$. The same descent is certified independently from Galois symmetry. Interchange $s$ with $-s$ and for $\kappa=2$ negate the resulting $Y$ to preserve the chosen infinity convention. Each surviving local branch pattern is invariant under this operation. Full column rank forces its unique rational solution to be fixed; in particular $B=0$. The descending classification in DescendingChanges.md now gives the entire list. The exact-recovery and symmetry entrypoints both check the stated counts.

Finally, a rational section with a genuine affine pole has at least three poles among the coordinate functions $b,s,x$ on this genus-zero curve, counting the two geometric infinities. Siegel's theorem gives only finitely many integral specializations of these three coordinates. For the linear companion family, the same conclusion follows from the resultant of a reduced rational numerator and denominator over the $k$-line. These conclusions apply separately to each fixed section.
