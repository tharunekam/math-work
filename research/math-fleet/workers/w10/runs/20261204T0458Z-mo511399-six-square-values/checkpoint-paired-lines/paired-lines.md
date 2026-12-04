# Six marked inputs on two secants

The construction chooses disjoint triples of positive integers having the same product $P$. Write $g_i,h_i$ for the sum and the sum of pair products in triple $i$, with differences $\Delta g=g_1-g_2,\ \Delta h=h_1-h_2$. On a cubic $1+AX+BX^2+CX^3$ suppose each triple lies on a line $y=m_i X+n$ with a common intercept. For positive integer coefficients we can take $n>0$. The identities in classification.md give
\[
C=(n^2-1)/P,\qquad m_1-m_2=-C\Delta h/(2n),\qquad
m_1+m_2=-2n\Delta g/\Delta h.
\]
If $\Delta h=0$, equality of the original identities forces the same line and the same three roots. Otherwise $n\mid\Delta h$ as $\gcd(C,n)=1$, and $\Delta h/n$ divides $2\Delta g$. The intercept lies below $11P/6$ because $h_i/P=\sum_{x\in X_i}1/x\le11/6$. The CRT gives all possible intercepts from $n^2\equiv1\bmod P$. Once candidate slopes are integral, $A=2m_1n+Ch_1$ and $B=m_1^2-Cg_1$. An integral split as $z^3-Az^2+Bz-C=(z-a)(z-b)(z-c)$ supplies the target coefficients. Every retained input is checked directly.

For positive distinct integer coefficients, $\alpha=A/C\le1,\ \beta=B/C\le11/6,\ C\ge6$. Any marked triple satisfies $(h-\alpha)^2=4(P+1/C)(g+\beta)$, so $0<9(h^2-4Pg)<18h+66P+6g+11$. For $x<y<z$, dividing the left quadratic expression $h^2-4Pg$ by $z^2$ gives $(y-x)^2-2xy(x+y)/z+(xy/z)^2$, which increases for $z\ge y$. The right bound divided by $z^2$ decreases. Its necessary inequality at $z=y$ is
\[
9y(y-4x)<18(1+2x/y)+66x+6(x+2y)/y^2+11/y^2.
\]
At $y\ge4x+2$ the left side is at least $72x+36$ whereas the right side is less than $66x+30$. Hence $y\le4x+1$. These filters bound the input shape without capping any coefficient.

The direct search completed $P=1,\ldots,5{,}000{,}000$ and the disjoint cohort of 108,063 products supported on primes at most 13 in $5{,}000{,}000<P\le10^{12}$. Neither produced a qualifying pair of integral slopes. For signed integer coefficient roots we also searched $P\le100{,}000$ without the positivity-dependent shape or coefficient filters. This produced 23,998 pairs of integer slopes and no compatible six-marked cubic splitting into three distinct nonzero integer coefficient roots. The counts include pairs of factor triples sharing an input until the final signed-split stage checks disjointness.

## Rational cubic before projective normalization

Normalize the common intercept to $1$ and allow the constant coefficient to be $1-CP$. For root $0$ this gives $C=1/P$. For a prescribed root $-1/a$, let $U_i=\prod_{x\in X_i}(1+ax)$. Equal squareclasses of the two $U_i$ are necessary. If $\Delta h\ne0$ and $U_1\ne U_2$, set $w=\pm\sqrt{U_1/U_2}$ and
\[
C=\frac{4(a\Delta h+\Delta g)(w-1)}{\Delta h^2(w+1)},\qquad
m_1=-\Delta g/\Delta h-C\Delta h/4,\quad
m_2=-\Delta g/\Delta h+C\Delta h/4 .
\]
If $U_1=U_2$ the nonzero value is $C=16U_1/(a\Delta h^2)$. With $\Delta h=0$, an alternative uses intercept zero, $C=a/U_1,\ m_1=1,\ m_2=\sqrt{U_2/U_1}$. Each cubic coefficient and the marked square identities follow by coefficient comparison. After removing the prescribed branch root we test the residual quadratic for two distinct rational roots. Each full split permits four branch choices for the projective pole and two orientations, followed by the rational common-divisor normalization from the earlier sextic packet.

On products up to 1,500 with $a\le16$ and the zero anchor, 21,086 constructed cubics produced 14 full rational splits. None of the 94 finite valid charts put all six marked coordinates beyond its three roots. The small control with marks $1,3,20$ and $2,5,6$ and common intercept 31 verifies the nontrivial secant construction directly on $1+398X-159X^2+16X^3$. Its cubic does not split rationally.

## Two earlier three-input specializations

At $v=36$ the earlier exactly enumerated inputs $4,8,33$ have positive square roots $1885,5049,40426$. At $v=148$ the inputs $13,36,145$ have square roots $87010,391645,3133306$. None of the sign choices makes either three-input set collinear. The always-present $v-3$ comes from $(0,1)$ and the point $(-1/c,0)$ on a line with the regular point. The other generic input is the tangent doubling of $(0,1)$.

The extra inputs 4 and 13 respectively give independent free rank directions. Use the standard full rational two-torsion Kummer map on the monic model. At an ordinary point its first two coordinates are $X-e_1,X-e_2$ modulo rational squares, and a zero factor at a branch point is replaced by the product of that root's two branch differences. The exact binary parity rows in rank-controls.json have rank four, including two independent torsion rows. Neither curve has a rational halving of a nontrivial two-torsion point. Only the largest root could be halved over the reals, and its positive difference $c-b$ is a nonsquare on both models. Thus the odd-order part of torsion maps to zero and the two rational two-torsion generators account for its whole image. At $v=36$, $(0,1)$ itself has a rational half on the monic model at $X=8820$; its generic rank direction is tested via that half. This certifies independence modulo torsion for the third input in each case.

The finite counts and the two symbolic classifications supply no unrestricted six-input answer.
