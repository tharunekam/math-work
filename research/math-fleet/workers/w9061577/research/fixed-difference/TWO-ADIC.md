# Complete 2-adic parity on six elliptic cyclic subgroups

For each rational seed in seed-points.gp, let $K=H-3P_0$ in the chosen short elliptic model. Pull back the cyclic subgroup $mK$, $m\in\mathbb Z$, by the elliptic-to-plane map with origin $P_0$. The constraints of the original problem require both $j+r$ and $z$ to be odd 2-adic integers.

| Target and fixed difference | Indices meeting the 2-adic requirement |
| --- | --- |
| $n=4,r=4$ (positive control) | $m$ even |
| $n=8,r=1$ (positive control) | Every $m$ |
| $n=8782,r=84$ | None |
| $n=8782,r=102$ | None |
| $n=8782,r=154$ | $m$ even |
| $n=8782,r=1274$ | None |

This is an unbounded statement about the indicated cyclic subgroups, independent of coefficient heights. Extending to whole Mordell-Weil groups additionally requires sufficient global generators and a finite-index argument.

## Formal neighborhoods

For the integral short Weierstrass equation $y^2=x^3+a_E x+b_E$, let $E_k$ be the identity neighborhood with formal parameter $-x/y\in2^k\mathbb Z_2$, $k\ge1$. The integral elliptic formal group preserves this neighborhood under addition and negation. For nonidentity $R\in E_k$ the parameters $s=1/x(R)$ and $u=y(R)/x(R)^2$ satisfy
$$v_2(s)\ge2k,\quad v_2(u)\ge k,\quad u^2/s=1+a_E s^2+b_E s^3.$$
If $dK\in E_k$, all multiples $(i+dm)K$ lie in $iK+E_k$. The program encloses the entire translate, so a decision covers every positive and negative $m$ at once.

For a nonidentity center $(x,y)$, addition of $R$ on the short equation gives the translated coordinates
$$x'=\frac{x+(a_E+x^2)s-2yu+(a_E x+2b_E)s^2}{(1-xs)^2},$$
$$y'=-y+\frac{2y(1+a_Es^2+b_Es^3)-(a_E+3x^2)u+(x^3-a_E x-2b_E)su-2y^2su+(a_E+3x^2)ys^2-(x^3-a_E x-2b_E)ys^3}{(1-xs)^3}.$$
These identities follow by substituting $s,u$ into the usual chord formulas and canceling $u^2/s$. Near the identity center the same cancellation is made directly on the inverse map. All calculations are ball operations at 220 bits of initial relative precision. A ball with insufficient precision causes the modulus to be doubled.

## Projective inverse charts

On the quartic map write $X=4x'-c/3,\ W=8y'$, and define
$$A=X^2-4q^2a,\quad B=dX+2q^2b,\quad C=d^2-4q^2c-4q^2X.$$
Represent its slope shift as $U/V$ using either $[U:V]=[B+2qW:A]$ or $[C:B-2qW]$. The equality of these charts follows from $B^2-(2qW)^2=AC$. Write $T=t_0V+U$ and
$$H=XU^2-dUV-2q^2V^2-12qj_0V^2-6qz_0T^2,\quad D=4q(2V^3+T^3).$$
The source outputs are $j_0+HV/D$ and $z_0+HT/D$. These formulas also apply at vertical lines $V=0$. Both charts are evaluated where their interval denominator is known nonzero; either independently encloses the same point.

Run `node research/fixed-difference/two-adic-cyclic.mjs`. It checks that the reported arithmetic progressions cover all integers without overlap and verifies the patterns above. For $r=84$ and $1274$ all seven terminal cosets have modulus at most eight. For $r=102$ the entire subgroup is one terminal coset. The original integer equality is not claimed for any $8782$ case.
