# A two-term finite cell and degree-six integer direction above price 3/2

The parameters $A=8192$, $J=2^{30}$, $M=10A$, and integer direction radius $D=10000$ give an unconditional cubic-price comparison greater than $1.506574810968$ through the geometric pair-sum packing inequality. Two integrated terms and a polynomial of degree six suffice. This gives a smaller algebraic route to a strict improvement over $3/2$. The stronger estimates in *RationalGeometricPairCharges.md* use higher-degree polynomials.

Write $r=(A-1)/A$, $\alpha=r^2$, $u=t^2$, and $z=u-u^2$. The pointwise test is $P(u)=1+(u-u^2)/2$. For $0\le u\le1$ one has $P(u)\le(1-u+u^2)^{-1/2}$ because
\[
(1-z)(1+z/2)^2=1-3z^2/4-z^3/4.
\]
Take $F(t)=t+t^3/6-t^5/10$, so $F(1)=16/15$. The finite cell is
\[
R(u)=1+\frac{1+\alpha+\alpha^2}{6}u
       -\frac{1+\alpha+\alpha^2+\alpha^3+\alpha^4}{10}u^2.
\]
It satisfies $F(t)-F(\alpha t)=(1-\alpha)tR(t^2)$ exactly. Also $\alpha R(u)\le P(u)$ for every $0\le\alpha,u\le1$. To check this, $\alpha R-P$ is convex in $u$. Its value at zero is $\alpha-1$. Its value at one is $(\alpha-1)(30-2\alpha-4\alpha^2-6\alpha^3-3\alpha^4)/30$, which is nonpositive. A direct natural-number certificate clears denominators, writes $\alpha=a/(a+b)$ and $u=x/(x+y)$, and expresses the difference as a polynomial with nonnegative coefficients. The verifier recovers its $6$-by-$3$ coefficient matrix.

For directions, put $w=1-t^2$ and
\[
H(w)=262144+65536w+24576w^2+10240w^3+4480w^4+2016w^5+924w^6.
\]
Set $Q=262144$ and $\eta=9978/10000$. In increasing powers of $w$ the polynomial $2Q^2-(2-w)H(w)^2$ has seven vanishing coefficients at degrees zero through six. At degrees seven through thirteen its coefficients are
\[
449839104,\quad98402304,\quad32800768,\quad12300288,\quad
4892160,\quad2018016,\quad853776.
\]
They sum to $601106416$. The single integer comparison $2\cdot9978^2Q^2<10000^2(2Q^2-601106416)$ gives
\[
2\eta^2\le(1+t^2)H(1-t^2)^2/Q^2\le 2
\]
throughout the unit interval.

Use $x=\lfloor DtH(w)/Q\rfloor$ and $y=\lfloor DH(w)/Q\rfloor$. The upper direction inequality gives $x^2+y^2\le2D^2$. For the lower bound, $H(w)\ge Q$ and $1+t\le2(1+t^2)$, hence
\[
xt+y\ge D(1+t^2)H(w)/Q-(1+t)
       \ge (D-2)(1+t^2)H(w)/Q
       \ge 9976\sqrt{2(1+t^2)} .
\]
The last comparison uses $(D-2)\eta\ge9976$.

For offset $d$ set $t=\alpha^d$ and let $s_d$ be the least nonnegative integer with $r^{12s_d}(1+t^6)\le1$. This shift is positive and at most $A$. Minimality gives $r^{6s_d}\sqrt{1+t^6}\ge r^6$. Combining the floor inequality, $1+t^6=(1+t^2)(1-t^2+t^4)$, and the finite-cell estimate gives
\[
r^{6s_d}(x t^2+yt)
 \ge 9976\sqrt2\,r^6\alpha t R(t^2).
\]
The offsets telescope under $F(t)-F(\alpha t)$. At offset zero one orientation occurs, and $\alpha R(1)\le1$ covers its subtraction. The lost endpoint has $F(\alpha^{M+1})\le 2^{1-20}$ because $F(v)\le2v$ and $r^A\le1/2$. The lower factor on the number of geometric ranks at each offset is $J-M-A>0$.

In the normalization of *FiniteEllipticCubicPrice.md*, put $\Theta=\alpha(16/15-2^{1-20})/(1-\alpha)$. The resulting certified ratio is
\[
\frac{(1-r^4)^4\,2(9976)^2(J-M-A)^2r^{12}(2\Theta-1)^2}
 {10000^2[8J(1-r^4)+16][J(1-r^{12})+2]}>1.506574810968.
\]
The fully rational verifier prints the reduced fraction, checks coefficient signs, and compares $8384$ independent pairs of small rational coordinates against both integer direction bounds. Run `node verify_first_elliptic_cell.mjs`. The algebraic identities and their signs hold at all rational coordinates; the sample checks exercise the integer floor implementation. End-to-end kernel status of the geometric reduction is recorded separately.
