# The square factors behind the fifth input of (5,24,3749)

Let \(a=t-1,\ b=4t,\ c=t(4t+1)^2-1\), for integral \(t\ge2\). The input \(x=4t^2+1\) gives
\[
 1+ax=t(2t-1)^2,\qquad 1+cx=t(8t^2+2t+1)^2.
\]
The product of all three factors is a square exactly when \(16t^3+4t+1\) is a square. If it equals \(s^2\), then \((4t,2s)\) is integral on \(Y^2=X^3+4X+4\). Von Känel and Matschke computed all \(S\)-integral points on each minimal model of conductor at most 1000, for \(S\) the first twenty primes, by an elliptic logarithm sieve. Their entry for the displayed model, conductor 344 and Cremona label 344a1, has fourteen affine points in seven pairs. Four pairs have abscissa denominators 36, 529, 3481 and 7952400. The remaining pairs are \((0,\pm2),(1,\pm3),(24,\pm118)\). Every integral point is \(S\)-integral, so this exhausts all integral abscissas. Consequently **\(t=6\) is the only integer \(t\ge2\)** for this input. It gives \(x=145,\ s=59\) on the previously published five-input triple. [Von Känel and Matschke, complete computation](https://bmatschke.github.io/solving-classical-diophantine-equations/) · [Full data, 344a1 row](https://bmatschke.github.io/solving-classical-diophantine-equations/s-integral-points-on-elliptic-curves-of-bounded-conductor/sIntegralPoints__maxN1000_n20.txt) · [Cremona and Sutherland, reviewed integral-point reliability](https://www.lmfdb.org/knowledge/show/rcs.rigor.ec.q) · [Published examples](https://www.comima.mg/en/resources/dujella-2026-c1-05-produit-carre-six-valeurs/)

The other simple input with the same two square classes is \(x=1\), giving \(1+ax=t,\ 1+cx=t(4t+1)^2\). It works precisely when \(4t+1\) is square, or \(t=n(n+1)\). In fact we can determine **all polynomial formulas** with these two prescribed square classes. Of these formulas only \(x=1\) produces positive integral inputs and square products for infinitely many integral \(t\).

## Two complete polynomial orbits

Let \(x\in\mathbb Q[t]\), with \(1+ax=t y^2,\ 1+cx=t z^2\) for rational functions \(y,z\). Both \(y,z\) are polynomials, since a finite pole of a square has even order and multiplying by \(t\) can remove at most one order. Eliminating \(x\) gives
\[
 c y^2-a z^2=8t(2t+1).
\]
Put \(D=ac=(t-1)(4t-1)(4t^2+3t+1)\), \(H=4t^2-t-1\), \(U=16t^2-8t-3\), \(V=HU-8t+2\). The curve \(s^2=D\) is smooth after projective normalization and has two rational points at infinity. The unit \(\eta=(V+U s)/4\) has norm one since \(V^2-DU^2=16\).

Up to an overall sign, every solution comes from one of the following two seeds or its conjugate (change the sign of \(z\)). Apply an arbitrary integral power of the displayed transformation.
\[
 (y_0,z_0)=(1,4t+1)\quad\hbox{or}\quad(2t-1,8t^2+2t+1),\qquad
 (y,z)\longmapsto ((Vy+aUz)/4,(cUy+Vz)/4).
\]
Both seeds have \(y(1)=1\). Since \(a(1)=0,\ V(1)=4\), the transformation and its inverse preserve this value. Hence \(x=(t y^2-1)/(t-1)\) is a polynomial for every entry of the two orbits.

To prove completeness, form \(f=c y+s z\), whose norm is \(8ct(2t+1)\). At each of the three simple roots of \(c\) there is one ramified point, where \(f\) has order one. At each of \(t=0,-1/2\) there are two unramified rational points, and \(f\) has a simple zero at precisely one of the two. There are no other finite zeros or poles. At \(t=0\) designate the point with \(s=1\) and at \(t=-1/2\) the point with \(s=3/2\). The first seed vanishes at the first designated point alone, the second seed at neither. Their conjugates give the two complementary choices. Thus every possible finite divisor is represented. Dividing by the corresponding seed leaves a norm-one unit on the affine curve.

For completeness, an affine unit has the form \(P+sQ\) with polynomial \(P,Q\), because \(D\) is squarefree and the affine coordinate ring is normal. Its signed pole order at the first infinity defines a homomorphism to \(\mathbb Z\), with constant kernel. A nonconstant norm-one unit with positive pole order has order \(2+\deg Q\), since its conjugate has a zero there. The order of \(\eta\) at that infinity has absolute value four. The positive generator of the image must divide four and cannot be one. It cannot be two either. In degree two, \(Q\) would be a nonzero constant and \(P\), after choosing the sign, would be \(QH\) by comparison at infinity. But \(H^2-D=4t\) is nonconstant. Thus the image is \(4\mathbb Z\) and every norm-one unit is \(\pm\eta^j\). This proves the orbit claim without any numerical period assumption.

## A uniform bound for a recurrent input in these orbits

A rational formula \(x(t)\) taking integral values at infinitely many integer parameters must be a polynomial: subtract its polynomial part of bounded denominator and use that the proper part tends to zero. Suppose that the input is positive and the three-factor product is square infinitely often. In these orbits this makes \(N=1+4t x\) an integer square infinitely often, since the other two factors multiply to the rational square \(t^2y^2z^2\). The degree \(d=\deg x\) is even by the formula above. The odd-degree \(N\) consequently has exactly one odd finite root. Indeed three or more would give a positive-genus square-root curve, with only finitely many integral parameter values by Siegel's theorem (clear the fixed coefficient denominators).

Here \(d\le29\). To see this put \(X=abcx\) and take square roots of \(u=X+bc,\ v=X+ac,\ w=X+ab\) in their common cover \(L\) of the \(t\)-line. Denote its degree by \(n\) and the roots by \(r_1,r_2,r_3\). This cover has genus at least one because \(r_1=2t y\sqrt c,\ r_3=2t z\sqrt a\), so it contains the genus-one field \(\mathbb C(t,\sqrt{ac})\). The three pair differences are \(c(b-a),b(c-a),a(c-b)\). Each has degree four. Their union has exactly ten distinct finite roots, from \(a,b,c,3t+1,2t+1,4t+1,4t^2+t-1\), and there is no triple coincidence.

For the four ratios \((r_1\pm r_2)/(r_1\pm r_3)\), using independent signs, the summed finite pole order is \(2n\deg(u-w)=8n\). A simultaneous numerator and denominator zero would give a triple coincidence. At a point over infinity with ramification index \(e\), the roots have common pole order \(e(d+5)/2\). For either pair, one sign has that order, and the other has the order prescribed by the product of the two signs, of pole order \(4e\). Exactly one ratio contributes a pole there, of order \(e(d+1)\). Thus the sum of the four degrees is \(n(d+9)\).

For a nonconstant ratio \(h\) we use \(\deg h\le2g(L)-2+\#h^{-1}\{0,1,\infty\}\), by Riemann–Hurwitz. A constant ratio contributes degree zero and can be omitted, retaining the same upper bound with four copies of \(2g(L)-2\) because \(g(L)\ge1\). The three fibers can occur only at the ten fixed points and infinity. The cover can ramify in addition at no more than the one odd root of \(N\), as \(u,w\) already have the given square factors and \(v=acN\). Each ramification index is at most two. Summing Riemann–Hurwitz for \(L\) together with the four estimates, the ten points and infinity contribute at most \(4n\) each, counting ramification and fiber incidence together. The additional point contributes at most \(2n\) through ramification alone. This gives \(n(d+9)\le -8n+44n+2n=38n\). [Detailed counting with four ratios](QuarticUniformDegreeBound.md)

## Exhausting the bounded indices

At the infinity where \(s\sim 4t^2\), the pole order of \(f\) for the first seed is 3, and for the second seed 4. Write this integer as \(m\). The two signed pole orders on multiplication by \(\eta^j\) are \(m+4j\) and \(5-m-4j\), since the norm has degree five. They differ by an odd number. Taking \(y=(f+\bar f)/(2c)\) therefore gives
\[
 d=2\bigl(\max(m+4j,\,5-m-4j)-3\bigr).
\]
Conjugation replaces a seed and \(j\) by the original seed and \(-j\) in this enumeration of \(y\)-coordinates.

For \(m=3\) the bound leaves \(-3\le j\le3\). For \(m=4\) it leaves \(-4\le j\le3\). The [exact finite-field checker](verify-cross-quadruple-ladder.mjs) computes all fifteen \(N\) and finds that in each case its reduction modulo 251 has unchanged degree and is squarefree. The polynomial formulas have denominators powers of two, so squarefreeness of these degree-preserving reductions implies squarefreeness over the rationals. The only \(N\) of degree one in this list belongs to the first seed at \(j=0\), i.e. \(x=1\). Every other member of the two infinite orbits works for at most finitely many integral parameters. The isolated \(x=145\) at \(t=6\) illustrates this distinction.

~~~sh
node verify-cross-quadruple-ladder.mjs
~~~
