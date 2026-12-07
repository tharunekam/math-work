# All recurring rational inputs in the primitive tangent family

For positive integers \(u\equiv3\pmod4\), consider
\[
 F_u(x)=(1+x)(1+(u+1)x)(1+u^2x).
\]
Suppose \(X\in\mathbb Q(u)\) is positive and integral at infinitely many such parameters and \(F_u(X(u))\) is a square at those parameters. Then
\[
 \boxed{X(u)=\frac{u-3}{4}\quad\text{or}\quad X(u)=u-2.}
\]
Both functions attain positive integral squares for every sufficiently large parameter in the progression. Their square roots are respectively \((u+1)(u-1)(u-2)/8\) and \((u-1)(u^2-u-1)\).

The complete argument below uses polynomial identities, polynomial Pell equations, finite reduction, and exact rational-parameter certificates. The numerical fibers \(u=35\) and \(u=147\) have the additional isolated inputs recorded in [FiberRigidity.md](FiberRigidity.md). The theorem classifies a single rational function recurring at infinitely many parameters.

## Degree and squarefree reductions

A rational function integral at infinitely many unbounded integers is polynomial. Divide it into a rational polynomial and a proper rational remainder. Polynomial values have a fixed common denominator, while the remainder tends to zero. Integrality eventually forces the remainder to vanish, and infinitely many zeros make it identically zero.

Write
\[
 A=1+X,\quad B=1+(u+1)X,\quad C=1+u^2X,\quad \phi=u^2-u-1.
\]
The leading coefficient \(k\) of a nonconstant positive recurring \(X\) is positive. Put \(h=1/k\). After removing polynomial square factors, the new ordinate is rational with a fixed denominator bound, since its square is a rational polynomial evaluated at integers. Clearing this fixed denominator gives integral points. A squarefree part of \(ABC\) of degree at least three then gives a positive-genus curve with only finitely many such points, by Siegel's theorem. Its degree is therefore at most two.

For completeness, the degree bound in [TangentTree.md](TangentTree.md) follows from
\[
 f=\frac{2(u+1)X+u+2}{u},\qquad f^2-1=Dv^2.
\]
The monic squarefree polynomial \(D\) is supported on \((u^2-1)\phi\) and the at most two residual roots of \(ABC\). It has even degree \(2e\le6\). The function \(S=uf'/v\) is polynomial of degree \(e\), including at the possible pole at zero. At a zero of \(C\),
\[
 f=\frac{u^3+2u^2-2u-2}{u^3}.
\]
Consequently \(\gcd(C,C')\) divides
\[
 D(-2u^2+4u+6)^2-4S^2\phi(u+1)^2(u-1).
\]
This polynomial has degree \(2e+5\le11\). There are at most six odd-order zeros of \(C\), giving \(\deg\gcd(C,C')\ge(\deg X-4)/2\). Hence \(\deg X\le26\).

Positive constants and affine inputs are classified in the cited paper. [EvenInputs.md](EvenInputs.md) excludes every positive even degree. It remains to treat
\[
 \deg X=2n+1,\qquad 1\le n\le12.
\]
The squarefree part of \(ABC\) now has degree zero or two.

Throughout the proof, \(P,Q,R\) denote the monic polynomials appropriate to the displayed factorization. Expressions for \(A,B,C\) in a factorization are divided by their common leading coefficient \(k\).

## Where odd multiplicities can occur

The identities
\[
 (u+1)A-B=u,\qquad u^2A-C=u^2-1,\qquad u^2B-(u+1)C=\phi
\]
locate every common zero of two factors. Outside \(0,\pm1\), the roots of \(\phi\), and the residual squarefree roots, each factor has even multiplicity. The two roots of \(\phi\) have the same multiplicity parity in each rational polynomial.

Four binary exponents describe the shared odd factors. A shared \(u\) belongs to \(A,B\), the shared \(u-1,u+1\) belong to \(A,C\), and the shared \(\phi\) belongs to \(B,C\). The residual roots are assigned to individual factors. All remaining parts are monic squares. Coincident residual and shared roots are included, with displayed even multiplicities absorbed into a square.

An irreducible residual quadratic belongs wholly to one factor. If the two residual roots belong to different factors, both are rational.

## A residual polynomial wholly in one factor

This section also covers a constant squarefree part.

If the residual belongs to \(B\), degree parity gives
\[
 A/k=(u-e)P^2,\qquad C/k=(u-e)\phi^\gamma R^2,\qquad e\in\{-1,1\}.
\]
Positivity at zero forces \(\gamma=0\) for \(e=-1\) and \(\gamma=1\) for \(e=1\).

For \(e=-1\), the identity between \(A,C\) becomes
\[
 (R-uP)(R+uP)=h(1-u).
\]
Its degree forces \(\deg X=1\). For \(e=1\), it becomes
\[
 (uP)^2-\phi R^2=h(u+1).
\]
All polynomial norm solutions are generated from \(u+\sqrt\phi\) or its conjugate by powers of the quadratic unit. At \(u=0\), the trace condition \(uP=0\) forces the unit value to be a root of unity unless its exponent is zero. The sum of its square and its inverse square is \(-6/5\), which cannot be a rational algebraic integer. The exponent is zero, giving \(\deg X=1\). These two cases yield exactly the two affine functions in the theorem.

If the residual belongs to \(A\), positivity gives the same two possibilities for the fixed parts of \(B,C\). The choice \(e=-1,\gamma=0\) gives
\[
 (uQ)^2-((u+1)R)^2=h\phi,
\]
whose degree excludes \(\deg X\ge3\). The choice \(e=1,\gamma=1\) gives
\[
 (uQ)^2-(u^2-1)R^2=h.
\]
Consequently \(uQ\) is proportional to \(T_m(u)\), with \(m=n+1\) odd. In the original normalization,
\[
 B=\phi\frac{T_m(u)^2}{u^2},\qquad A=\frac{B+u}{u+1}.
\]
For \(m=3\),
\[
 A=(u-1)(16u^4-16u^3-24u^2+8u+9)
\]
is squarefree. For odd \(m\ge5\), \(A\) is positive at every positive zero of \(T_m\) and negative at every positive extremum below one. Also \(A(1)=0\) and \(A'(1)=2-m^2\ne0\). Interlacing gives at least \(m-1\) odd-order real zeros. Since \(\deg A\) is odd, its squarefree degree is at least \(m\ge5\). The factorization permits at most three.

If the residual belongs to \(C\), three of the four fixed parts of \(A,B\) give respectively
\[
 Q^2-(u+1)^2P^2=-hu,\qquad
 (u+1)^2P^2-\phi Q^2=hu,\qquad
 Q^2-(u^2-1)P^2=-hu.
\]
The first factors as a difference of squares of degree too large for its linear norm. The other two give a sum of real squares equal to zero at \(u=0\). Both polynomials would vanish there, contradicting the simple norm zero. The remaining identity is
\[
 (u^2-1)P^2-\phi Q^2=hu.
\]
On \(w^2=(u^2-1)\phi\), put \(H=(u^2-1)P+wQ\) and \(H_0=(u^2-1)+w\). Both have norm proportional to \(u(u^2-1)\). Their finite zeros agree after choosing \(H_0\) or its conjugate. If \(\deg P=\deg Q=n\), the quotient has divisor \(n\delta\) or \((n+1)\delta\), where \(\delta\) is the difference of the points at infinity.

This infinity difference has infinite order. The quartic discriminant is 20, and its good reductions at 3 and 7 have 6 and 10 points. Rational torsion has order dividing two. The infinity difference is nonzero. Order two would require a constant polynomial norm of degree two, but its forced approximation satisfies
\[
 L=u^2-\frac u2-\frac98,\qquad L^2-(u^2-1)\phi=\frac u8+\frac{17}{64}.
\]
Thus \(\delta\) has infinite order, excluding \(n\ge1\).

## Ten positive patterns with separated residual roots

Let \(r,s\in\mathbb Q\) be the separated residual roots. Degree parity and positivity at \(B(-1)=C(0)=1\) leave the following possibilities.

| Residual factors | \(A/k\) | \(B/k\) | \(C/k\) | Resolution |
|---|---|---|---|---|
| \(A,B\) | \(u(u+1)(u-r)P^2\) | \(u(u-s)Q^2\) | \((u+1)R^2\) | Forced norm fibers |
| \(A,B\) | \(u(u-1)(u-r)P^2\) | \(u\phi(u-s)Q^2\) | \((u-1)\phi R^2\) | Real norm identity |
| \(A,C\) | \((u-r)P^2\) | \(Q^2\) | \((u-s)R^2\) | First parameter pencil |
| \(A,C\) | \((u-r)P^2\) | \(\phi Q^2\) | \(\phi(u-s)R^2\) | Chebyshev reduction |
| \(A,C\) | \((u^2-1)(u-r)P^2\) | \(Q^2\) | \((u^2-1)(u-s)R^2\) | Sign at one |
| \(A,C\) | \((u^2-1)(u-r)P^2\) | \(\phi Q^2\) | \((u^2-1)\phi(u-s)R^2\) | Chebyshev reduction |
| \(B,C\) | \(uP^2\) | \(u(u-r)Q^2\) | \((u-s)R^2\) | Second parameter pencil |
| \(B,C\) | \(uP^2\) | \(u\phi(u-r)Q^2\) | \(\phi(u-s)R^2\) | Rational torsion parameters |
| \(B,C\) | \(u(u^2-1)P^2\) | \(u(u-r)Q^2\) | \((u^2-1)(u-s)R^2\) | Exterior Chebyshev zero |
| \(B,C\) | \(u(u^2-1)P^2\) | \(u\phi(u-r)Q^2\) | \((u^2-1)\phi(u-s)R^2\) | Sign at the residual root |

The fourth row gives
\[
 (uQ)^2-(u+1)(u-s)R^2=h,\qquad s>0.
\]
A rational zero of a Chebyshev polynomial is zero itself. The zero at \(u=0\) forces \(s=1\), reducing to the preceding one-factor case. In the sixth row the norm is
\[
 (uQ)^2-(u-1)(u-s)((u+1)R)^2=h,\qquad s<0.
\]
The same argument forces \(s=-1\). It would make \((u+1)R\) proportional to \(U_{m-1}(u)\), which is nonzero at \(-1\).

In the fifth row, \(A(1)=0\) would give \(B(1)=-1\), contradicting its positive square normalization. In the ninth row \(r>1\), and
\[
 (u-r)Q^2-(u-1)((u+1)P)^2=-h.
\]
The weighted quadratic Pell solutions have their square-factor zeros between 1 and \(r\), so the forced zero at \(-1\) is impossible. In the last row, evaluation at \(\pm1\) gives \(-1<r<1\). For \(r\ne0\), evaluation of \(A\) at \(r\) gives
\(1/(r+1)=k(r^2-1)P(r)^2\), a sign contradiction. For \(r=0\), the norm at zero gives \(P(0)^2=-h\).

The elementary Chebyshev assertion follows from the root-of-unity representation. A rational Chebyshev zero must be among \(0,\pm1/2\), and the latter two never occur as zeros of an integer-index \(T_m\).

## The real norm identity

The second row reduces to
\[
 (u^2-1)R^2-u^3(u-s)Q^2=-h,
 \qquad \deg R=n,\quad \deg Q=n-1.
\]
At \(\pm1\), one obtains \(-1<s<1\). Set \(J=(u^2-1)R'+uR\). Differentiation gives
\[
 2RJ=u^2Q\bigl((4u-3s)Q+2u(u-s)Q'\bigr).
\]
Since \(\gcd(R,u^2Q)=1\), degree and monicity give \(J=(n+1)u^2Q\).

If \(s\ne0\), set \(D=(u^2-1)u(u-s)\) on the interval between zero and \(s\), where \(D>0\), and put
\[
 H=(u^2-1)R+uQ\sqrt D.
\]
Its norm is \(h(1-u^2)>0\). The real function
\[
 \log\frac{|H|}{\sqrt{h(1-u^2)}}
\]
has value zero at both endpoints, while its derivative is \((n+1)u/\sqrt D\), of constant nonzero sign. This is impossible. For \(s=0\), the norm would make \(u^2Q\) proportional to a Chebyshev polynomial, giving a double zero at zero. Chebyshev zeros are simple.

## The twelve forced norm fibers

The first row gives
\[
 R^2-u(u-r)(uP)^2=h(1-u).
\]
The case \(r=0\) is excluded by factoring the difference of squares. Otherwise evaluation at one gives \(r=1-t^2\) with rational \(t\). Complete quadratic norm orbits come from
\[
 F_0=u-1+t,\quad G_0=1,\quad D=u(u-r),
\]
with
\[
 F_{j+1}=\frac{(2u-r)F_j+2DG_j}{4},\qquad
 G_{j+1}=\frac{2F_j+(2u-r)G_j}{4}.
\]
At degree \(2n+1\), \(G_n(0)=0\) forces \(t=-(2n+1)\), hence \(r=-4n(n+1)\). The norm coefficient is
\[
 h=\left(\frac{r^2}{16}\right)^n(t-1)^2.
\]
Writing \(P=G_n/u\), the remaining factor divided by its prescribed \(u\) is
\[
 \frac{(u+1)^2(u-r)P^2}{h}-1.
\]
For every \(1\le n\le12\), it is squarefree of degree \(2n+1\). It cannot be a linear factor times a square. The auxiliary verifier checks the norm, exact divisibility, degree, and coprimality with the derivative.

## Complete rational-parameter tests for the two pencils

For the third row, the norm
\[
 Q^2-(u+1)(u-r)P^2=-hu
\]
at zero gives \(r=-t^2\). The reducible cases \(t=\pm1\) are excluded by a difference-of-squares factorization. All remaining norm orbits arise from \(P_0=1,Q_0=u+t\) through
\[
 \begin{aligned}
 P_{j+1}&=\frac{2Q_j+(2u+1+t^2)P_j}{4},\\
 Q_{j+1}&=\frac{(2u+1+t^2)Q_j+2(u+1)(u+t^2)P_j}{4}.
 \end{aligned}
\]
Here \(h=(1-t^2)^{2n}(t-1)^2/16^n\), and the normalized third factor is
\[
 C_0=C/k=u^2(u+t^2)P_n^2+h(1-u^2).
\]
The signed parameter \(t\) accounts for both finite norm zeros. The monic noncancelling infinity branch fixes the degree orientation. The branchpoint case \(t=0\) is included.

For the seventh row, \(r>-1\), and
\[
 (u-r)Q^2-(u+1)P^2=-h.
\]
The complete weighted Pell sequence is
\[
 P_n=\frac{(r+1)^n}{4^n}
 V_n\!\left(\frac{2u+1-r}{r+1}\right),\qquad
 h=\frac{(r+1)^{2n+1}}{16^n},
\]
where \(V_0=1,V_1=2z-1,V_{j+1}=2zV_j-V_{j-1}\). Here
\(C_0=C/k=u^3P_n^2+h(1-u^2)\).

A linear factor times a square would give a repeated root of \(C_0\). Put \(m=2n+1\). Differentiation and the norm identities force that root to satisfy respectively
\[
 \begin{aligned}
 J_{AC}&=(u-3)^2(u+t^2)(u+1)
       -(mu-t)^2(u-1)\phi=0,\\
 J_{BC}&=(u-r)(u-3)^2(u+1)
       -m^2u^2(u-1)\phi=0.
 \end{aligned}
\]
The arguments \(0,\pm1\), and \(-t^2\) excluded during the derivation contribute no repeated roots for admissible parameters. The verifier checks the exact derivative identities before computing a resultant.

Both \(J\)'s have leading coefficient \(-m^2\). Dividing \(C_0\) by \(J\) introduces no parameter-dependent denominator. The resultant of the remainder and \(J\) is therefore a complete necessary condition. After removing a nonzero rational scalar, the first resultant has the factor \((t+m)^2\). At \(t=-m\), \(C_0\) is fully squarefree. The quotient has no rational root. The second resultant has no rational root.

The following primes certify these assertions. Each integer polynomial has nonzero leading coefficient modulo the indicated prime and has no root in that finite field.

| Degree \(2n+1\) | First pencil prime | Second pencil prime |
|---|---|---|
| 3 | 7 | 17 |
| 5 | 11 | 47 |
| 7 | 47 | 13 |
| 9 | 47 | 13 |
| 11 | 7 | 23 |
| 13 | 67 | 7 |
| 15 | 23 | 7 |
| 17 | 11 | 163 |
| 19 | 11 | 17 |
| 21 | 43 | 13 |
| 23 | 19 | 43 |
| 25 | 11 | 53 |

These tests cover every rational parameter size. A rational root whose denominator is divisible by the prime would contradict the nonzero leading coefficient after clearing denominators. Every other rational root would reduce to a finite-field root.

## The rational torsion parameters

The eighth row has
\[
 (u+1)P^2-\phi(u-r)Q^2=h,\qquad r>-1.
\]
Let
\[
 D_r=(u+1)\phi(u-r)
 =u^4-ru^3-2u^2+(2r-1)u+r.
\]
On \(w^2=D_r\), \(H=(u+1)P+wQ\) has norm \(h(u+1)\). Its divisor is the branch point at \(-1\), together with orders \(n\) and \(-n-1\) at the infinities. Since the divisor of \(u+1\) is twice that branch point minus the two infinities, the infinity difference has order dividing \(2n+1\).

The marked quartic maps to
\[
 E_r:\quad y^2=x^3-2x^2-(2r^2+3r)x+r^3+4r^2+4r+1.
\]
The infinity difference maps to
\[
 T_r=\left(\frac{r^2}{4}+2,\frac{r^3-8r+8}{8}\right).
\]
For a monic quartic with coefficients \(b,c,d,e\), the map is explicit. Put
\[
 c_0=c-\frac{b^2}{4},\quad y_0=\frac{b^3}{8}-\frac{bc}{2}+d,\quad
 z=2w+2u^2+bu+c_0.
\]
Then \(x=z-c_0,\ y=2zu+bz/2+y_0\) gives the Weierstrass model with coefficients \(c,\ bd-4e,\ d^2+b^2e-4ce\), and sends the second infinity to \((-c_0,-y_0)\). The rational singular value \(r=-1\) is already excluded by positivity.

Exact division polynomials at \(T_r\), for every odd order from 3 through 25, have rational roots only at \(r=0,4\). These occur precisely for orders divisible by three. The verifier proves this with the rational-root theorem and modular filters at primes from \(29,31,37,41,43\), including every candidate numerator and denominator. At both parameters \(T_r\) has order three.

Thus only \(n=1,4,7,10\) remain. The fundamental degree-three norm-one units \(U+V\sqrt{D_r}\) are
\[
 \begin{array}{c|c|c}
 r&U&V\\ \hline
 0&2u^3-2u^2-2u+1&2u-2\\
 4&(2u^3-10u^2+6u+13)/5&(2u-6)/5.
 \end{array}
\]
Starting from \((u^2-1)+\sqrt{D_0}\), or \((u+1)(u-3)+\sqrt{D_4}\), multiplication by these units to exponents \(0,1,2,3\) covers the required monic norm orbits. The remaining normalized polynomial divided by \(\phi\) is squarefree of degree \(2n+1\) in all eight cases.

## Completeness of the norm enumerations

For a nonsingular quadratic \(D\), a linear change of variable writes \(D\) as a constant multiple of \(t^2-1\). The substitution
\[
 t=(z+z^{-1})/2,\qquad \sqrt{t^2-1}=(z-z^{-1})/2
\]
identifies its affine coordinate ring over \(\mathbb C\) with \(\mathbb C[z,z^{-1}]\). Every unit is a scalar monomial. A polynomial element with prescribed linear norm has its single finite zero on one of the conjugate points over the norm root. Dividing by the corresponding displayed seed gives a unit. The signed seed parameters cover both choices, including the ramified cases. The monic leading branch determines the nonnegative index used above. Reducible quadratic cases were removed by their explicit difference-of-squares identities.

For the quartic norm at \(r=0,4\), the only finite norm zero is a branch point. The quotient of two solutions is a unit with divisor supported at infinity. The infinity difference has exact order three, so the displayed degree-three units generate these divisors. Conjugation reverses the infinity orientation and gives the same squared factors. This proves that the eight checked fibers exhaust the required degrees.

## Replay

The sources use exact integer and rational arithmetic in SymPy. The auxiliary check verifies the fixed quartic, its reductions, the Chebyshev residual, and the twelve forced norm fibers.

    python verify-recurring-auxiliary.py

The torsion check verifies the marked quartic map, every rational torsion parameter, and the eight remaining norm fibers.

    python verify-recurring-torsion.py

The critical-pencil check rebuilds all 24 resultants and their complete rational-parameter exclusions.

    python verify-recurring-critical-pencils.py

Every parity pattern is covered by the preceding reductions or one of these finite certificates. Together with the degree bound and the constant and affine results, this proves the classification.
