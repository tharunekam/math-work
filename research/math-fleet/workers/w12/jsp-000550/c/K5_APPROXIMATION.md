# Length-five approximation and finite-denominator coverage

## Scope

This note gives a mathematical necessary condition for any collision of two
disjoint length-five interval LCMs. It does **not** resolve Erdős 677 / JSP-000550.
The continued-fraction conclusion excludes only a specified range of reduced
center denominators when combined with the separately checked search.

The analytic argument below is proved explicitly here. The continued-fraction
classification uses Worley's published theorem; it is not yet formalized in
Lean. Any Lean companion certifies only the theorem explicitly stated in that
file, not this entire research note or the original conjecture.

## Exact setup

Write

\[
P(x)=x(x^2-1)(x^2-4),\qquad x=n+3,\quad y=m+3.
\]

An interval-LCM collision of length five implies

\[
aP(y)=bP(x),\qquad 0<a<b,\quad \gcd(a,b)=1,\quad ab\mid12.
\]

The seven possible coefficient pairs are

\[
(1,2),(1,3),(1,4),(1,6),(1,12),(2,3),(3,4).
\]

This standard defect reduction is recorded in Danesh and Bianchetti,
*Prime-Power Transport and a Three-Site Reduction*, Section 6.4, equations
(205)--(207):
https://ijmttjournal.org/public/assets/volume-72/issue-9/IJMTT-V72I9P101.pdf

The present argument starts from this exact polynomial equation. In particular,
it does not equate arbitrary product solutions with LCM collisions.

Let \(\alpha=(b/a)^{1/5}\). Then

\[
1<\alpha\le12^{1/5}<5/3.
\]

The last inequality follows from \((5/3)^5=3125/243>12\).
The number \(\alpha\) is irrational: if its reduced rational expression were
\(r/s\), coprimality in \(r^5/s^5=b/a\) would force \(b=r^5\), whereas
\(1<b\le12<2^5\).

## Sharp enough approximation bound, including n=0

**Lemma.** If \(3\le x<y\), \(aP(y)=bP(x)\), and the above coefficient
conditions hold, then

\[
0<\alpha-y/x<2/x^2.
\tag{A}
\]

Define \(F(z)=(1-z)(1-4z)\). For \(0<z\le1/9\), put \(t=1-9z\ge0\).
The following exact polynomial identity holds:

\[
F(z)-(1-6z/5)^5
=\frac{z}{84375}
\left(32t^4+1072t^3+14592t^2+64972t+3707\right).
\tag{B}
\]

All coefficients on the right are positive, so the right side is positive.
Also \(1-6z/5\ge13/15>0\).

Set \(z=x^{-2}\) and \(w=y^{-2}\). Then
\(0<w<z\le1/9\), and

\[
0<F(z)<F(w)<1.
\]

For the middle inequality use the exact factorization
\(F(w)-F(z)=(z-w)(5-4z-4w)>0\). For the outer inequalities,
each factor is positive and less than one. Dividing the polynomial equation by
\(a x^5\) yields

\[
(y/x)^5 F(w)=\alpha^5F(z).
\tag{C}
\]

The inequality \(F(z)<F(w)\) in (C) gives \(y/x<\alpha\). Since
\(F(w)<1\), identity (B) and (C) also give

\[
(y/x)^5>\alpha^5F(z)
>\left(\alpha(1-6/(5x^2))\right)^5.
\]

Taking increasing fifth roots of positive numbers gives

\[
0<\alpha-y/x<\frac{6\alpha}{5x^2}<\frac2{x^2}.
\]

This proves (A) for **all** \(x\ge3\); the case \(n=0\), \(x=3\), is included.
The elementary identity (B) was also checked by exact symbolic expansion.

## Reduced centers and continued fractions

Write \(x=gq\), \(y=gp\), where \(g=\gcd(x,y)\) and \(p,q\) are coprime
positive integers. Then (A) becomes

\[
0<\alpha-p/q<\frac{2}{g^2q^2}.
\tag{D}
\]

If \(g\ge2\), the right side is at most \(1/(2q^2)\), and the inequality is
strict. Legendre's criterion therefore makes \(p/q\) a regular convergent of
\(\alpha\). The only case requiring nonconvergent neighbors is \(g=1\).

For \(g=1\), use R. T. Worley, *Estimating |alpha - p/q|*, Journal of the
Australian Mathematical Society, Series A 31 (1981), 202--206, Theorem 1 and
the final corollary:
https://doi.org/10.1017/S1446788700033486

Theorem 1 at approximation constant 2 says that every necessary nonconvergent
has a representation by adjacent convergents with either sign and positive
integer coefficient product less than 4. The possible pairs are

\[
(u,v)\in\{(1,1),(1,2),(1,3),(2,1),(3,1)\}.
\tag{E}
\]

The theorem's additional form involving convergents indexed \(j+1\) and
\(j-1\) can occur here only with both coefficients equal to one and partial
quotient \(a_{j+1}=1\). It reduces to coefficient pair \((1,2)\) on
\((p_j,p_{j-1})\), since \(p_{j+1}=p_j+p_{j-1}\) and similarly for
denominators.

Consequently, enumerating regular convergents and all signed adjacent
combinations with \(|u|,|v|\le3\) is sufficient. A coefficient box of 12,
as used by the lane-B search, includes this set. The coefficient box alone
does not justify stopping a continued fraction at a given denominator.

## Certified-prefix tail bound

Here \(P_j/Q_j\) denotes the j-th regular convergent of \(\alpha\), with
\(Q_j=a_jQ_{j-1}+Q_{j-2}\). For sufficiently large j, all these denominators
are positive and increasing.

Every coefficient pair in (E) is coprime. Since adjacent convergent vectors
have determinant of absolute value one, the numerator and denominator of
\(uP_j\pm vP_{j-1}\) and \(uQ_j\pm vQ_{j-1}\) have gcd one. There is therefore
no further denominator shrinkage from reducing this fraction.

For every pair in (E), the absolute value of a nonzero signed denominator is
at least \(Q_{j-3}\):

* A sum is at least \(Q_{j-1}\).
* For \(v=1\), \(uQ_j-Q_{j-1}\ge Q_j-Q_{j-1}\ge Q_{j-2}\).
* For \(u=1\), put \(v=t\in\{1,2,3\}\). If \(a_j\ge t\), then
  \(Q_j-tQ_{j-1}\ge Q_{j-2}\).
* If \(a_j<t\), its absolute value is
  \((t-a_j)Q_{j-1}-Q_{j-2}\), which is at least
  \(Q_{j-1}-Q_{j-2}\ge Q_{j-3}\).

Thus, if the last **four** denominators in a certified common CF prefix are
already greater than a bound H, no later uncomputed convergent or required
Worley neighbor can have reduced denominator at most H. This condition is
conservative; it avoids a cancellation error at the CF stopping boundary.

For each of the seven roots, the exact rational isolating interval used by
the search gives a common continued-fraction prefix whose final denominators
are much greater than \(10^{60}\). The machine-readable prefix check belongs
to lane B: `b/k5-cf-prefix-coverage.json`. Its exact final-four values should
be checked before a bounded-completeness claim is used.

## What a negative finite search establishes

Combining (A)--(E), the certified-prefix tail check, and an exact all-scales
test for each generated direction excludes only collisions satisfying

\[
k=5,\qquad
\frac{n+3}{\gcd(n+3,m+3)}\le H.
\]

The all-scales test is relevant: it permits arbitrarily large common factor
g for each included primitive direction. The remaining directions with
reduced denominator greater than H are **not** excluded. Nothing in this
note bounds that denominator for the full Diophantine problem, resolves all
k, or constitutes organizer acceptance or a merged proof of JSP-000550.
