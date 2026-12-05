# Any two fixed extra heights have finitely many models

**Theorem.** Fix a positive coefficient $a$, a positive marked input $t$ and its positive rational normalization $P/Q$. For any two distinct positive integers $u,v$ other than $t$, there are only finitely many positive integral coefficient pairs $(b,c)$ consistent with these data and with marks at $u,v$. Equivalently, along any infinite sequence of distinct models in this family, for every fixed cutoff $H$ all but finitely many models have at most one nonanchor marked input at most $H$. In any such sequence of six-mark models, at least four of the six heights eventually exceed $H$.

The family fixes $c+1/t=\lambda(b+1/t)$ for $\lambda=(Q/P)^2(1+at)>0$, with $\lambda\ne1$ since $b\ne c$. At height $u$, the two roots of the squared ordinate as a quadratic in $z=b+1/t$ are $k_u$ and $k_u/\lambda$, where $k_u=1/t-1/u$. The pairs for $u$ and $v$ cannot coincide: $k_u\ne k_v$, and swapping both roots would give $\lambda^2=1$. When the pairs are disjoint, the genus-one quartic argument in `../fixed-height/FixedHeight.md` proves finiteness.

Suppose the pairs share one root. Clear fixed rational denominators by multiplying each ordinate by a fixed positive integer. The two conditions now have the form

$$y_u^2=A\,L(b)M(b),\qquad y_v^2=B\,L(b)N(b),$$

with fixed positive integers $A,B$ and three integral linear polynomials with distinct rational roots. We may choose their leading coefficients positive and omit the finitely many $b$ at which a factor is nonpositive. Write $L(b)=d h^2$ with $d$ positive squarefree. Every prime dividing $d$ either divides $A$ or divides $M(b)$, because $A L(b)M(b)$ is a square. Every common divisor of $L(b)=\alpha b+\beta$ and $M(b)=\gamma b+\delta$ divides the nonzero determinant $\alpha\delta-\gamma\beta$. Consequently only finitely many $d$ can occur.

Further, $A B M(b)N(b)$ is an integer square: it equals the square of the rational number $y_u y_v/L(b)$ and an integer rational square has an integral square root. Choose that integer $Z$. Then

$$d A B L(b)M(b)N(b)=(dhZ)^2.$$

For each $d$ this is a nonsingular cubic with three distinct roots. Its smooth projective model has genus one. Siegel's integral-point theorem gives only finitely many integral $b$. A union over the finitely many possible $d$, then over the finitely many pairs of heights at most $H$, proves the theorem.

The two fixed heights $1,19$ occur on infinitely many distinct coefficient models of the explicit ray in `../fixed-height/Finiteness.md`, so the upper bound of one nonanchor height is sharp. The theorem supplies no uniform effective cutoff for the exceptional coefficients. The integer identities used in the shared-root reduction are in `SharedRoot.lean`. The application of Siegel is mathematical. [Serge Lang, “Siegel's Theorem and Integral Points.”](https://doi.org/10.1007/978-1-4757-1810-2_8)

## Effective overlapping pairs with matched leading square class

If $(1+au)(1+av)$ is a square, the product $G_uG_v$ from `../effective-quartics/Effective.md` has square leading coefficient. For a shared root the product has a repeated primitive factor $(1+eb)^2$, with $e=u$ or $v$. Exact polynomial division gives a residual quadratic with integral coefficients $s^2 b^2+Jb+C$ and nonzero discriminant $\Delta=J^2-4s^2 C$. If the quartic is an integer square, the quadratic is an integer square $Y^2$, so

$$(2s^2 b+J-2sY)(2s^2 b+J+2sY)=\Delta.$$

Enumerating signed divisor pairs recovers every positive integer coefficient $b$ at arbitrary height. This closes the intersecting-pair exception in the effective matched-class enumeration; it complements the elementary quartic cutoff for disjoint pairs.

In the control there was one intersecting pair, excluded by the coefficient-integrality congruence. In the larger box $a\le12,t\le16,P,Q\le5,x\le80$ there were ten intersecting pairs. Four were impossible by integrality; signed divisor enumeration of the six remaining discriminants produced no three-mark model, in agreement with direct checks through $b\le1000$.
