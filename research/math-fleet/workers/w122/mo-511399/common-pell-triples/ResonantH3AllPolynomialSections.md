# All polynomial abscissas of the h = 3 resonant family

Let \(t=(64T^2-208)/9\), and set
\[
 A=(t+16)/64,\qquad E=(t+12)/36,\qquad C=(t+15)(t^2+15t+48)/576 .
\]
The full list of \(X\in\mathbb Q[T]\) such that \((1+AX)(1+EX)(1+CX)\) is a square in \(\mathbb Q(T)\) is
\[
 0,\quad 9,\quad t,\quad 4(t+2),\quad (t+6)(t+8)(t+14).
\]
The theorem ranges over all rational polynomial abscissas. Individual rational specializations may have additional integral abscissas.

The companion ResonantH3PolynomialSections.md proves the section identities. The constant classification is in ResonantGenericRankAndCharts.md. An odd-degree polynomial takes large negative values on one real tail, where all three coefficients are positive and grow without bound. The cubic product then has negative values. We treat every remaining positive even degree.

## Degree bound

Work over the algebraically closed constant field \(\mathbb C\). Over \(\mathbb C(T)\) adjoin
\[
 u^2=EC(1+AX),\qquad v^2=AC(1+EX),\qquad w^2=AE(1+CX).
\]
Their product has rational square root \(AEC\,y\), so the extension has degree \(N\le4\). The differences of the three displayed squares are \(C(E-A), E(C-A), A(C-E)\). Let \(S_0\) consist of infinity, the coefficient zeros and the pairwise coefficient collisions. At every other finite place a zero of one of \(1+AX,1+EX,1+CX\) is a unit for the other two, so its order is even. Thus the extension is unramified away from \(S_0\). In the \(t\)-line its finite base values are
\[
 -16,-12,\quad -15,\ \{t^2+15t+48=0\},\quad -48/7,\quad
 \{t^2+18t+48=0\},\quad -3,-11.
\]
These are ten distinct values, each with two distinct lifts to the \(T\)-line. Including infinity gives 21 places.

On the smooth projective curve of the extension, let \(S\) be the preimage of \(S_0\). Both \(f=(u-v)/(u-w)\) and \(1-f\) are units away from \(S\) by the three difference identities. At one place at infinity of ramification index \(e_0\), choose signs of the three functions so that \(u,v\) have the same leading term and \(w\) the opposite one. All three squares have degree \(d+10\), where \(d=\deg_T X>0\). Since \(u^2-v^2=C(E-A)\) has degree eight,
\[
 \operatorname{ord}(f)=e_0(d+2).
\]
In particular \(f\) is nonconstant. Riemann–Hurwitz for \(f\), using the fibers above \(0,1,\infty\), gives \(\deg f\le 2g-2+|S|\). Riemann–Hurwitz for the \(N\)-sheeted cover of the \(T\)-line gives \(2g-2+|S|=N(|S_0|-2)\). Consequently \(d+2\le4(21-2)=76\), or \(d\le74\).

## First two factors and their local equations

Write \(s=4T\), \(a=s^2-16\), \(e=s^2-25\). The first two coefficients are \(a/144,e/81\). The monic squarefree part \(\delta\) of \((aX+144)(eX+81)\) has even degree, and the leading coefficient is a rational square. Hence this product equals \(\delta Y^2\) with \(Y\in\mathbb Q[s]\). An odd root must also be a root of \(1+CX\) and hence a collision of \(C\) with \(A\) or \(E\). The seven possible monic irreducible factors, in bit order starting at the least significant bit, are
\[
 s-5,\ s+5,\ s-4,\ s+4,\ s^4-\tfrac{127}{2}s^2+841,\ s^2-\tfrac{181}{4},\ s^2-\tfrac{109}{4}.
\]
The factorizations and quartic irreducibility were verified in ResonantH3PolynomialSections.md. There are 64 even-degree products.

Set \(S=2aeX+81a+144e,\ P=2Y,\ K=ae\delta,\ D=81a-144e=-9(7s^2-256)\). Then
\[
 S^2-KP^2=D^2.
\]
Choose the sign of \(P\) so that the leading terms in \(S,P\sqrt K\) agree at infinity, using the monic branch of \(\sqrt K\). Since \(\deg S=d+4\) and \(\deg D^2=4\), the difference starts at \(s^{-d}\). Thus \(S\) is the polynomial part of \(P\sqrt K\), and the next \(d-1\) Laurent coefficients vanish. If \(2k=\deg K\), then \(\deg P=d+4-k\). Negative auxiliary degree is impossible. If \(\delta=ae\) (mask 15), the Laurent root is \(ae\) itself. The polynomial part then forces \(S=aeP\), contradicting \(D\ne0\). At \(s=\pm4,\pm5\) also impose the four linear conditions \(S=81a+144e\).

Over \(\mathbb Q\), the polynomial \(7s^2-256\) is irreducible and prime to \(K\). If \(P\) is zero modulo \(D\), so is \(S\). In the remaining case \(h=S/P\bmod D^2\) is a root of \(h^2=K\bmod D^2\). At a root \(x\) of \(D\) this yields
\[
 S(x)=h(x)P(x),\qquad S'(x)=h(x)P'(x)+\frac{K'(x)}{2h(x)}P(x).
\]
These give linear equations in the coefficients of \(P\), since \(S\) is its prescribed polynomial part.

## Finite certificate over two prime fields

The standalone verifier verify-resonant-h3-all-polynomial-sections.cjs runs all 37 degrees and all 64 products. Each prime, 1009 and 1033, works by itself. The polynomial \(D\) splits into two distinct roots, \(K\) is nonzero at both, and all fixed coefficients and right-hand sides are integral at both primes. The verifier enumerates the branch \(S=P=0\bmod D\) and every possible pair of unit-root signs at the two split roots. These include every rational branch. In detail, the split roots of \(D\) lift to \(\mathbb Z_p\). Any unit root of \(h^2=K\) there is integral, its residue uniquely fixes its lift, and the derivative above fixes its first-order term at the root. Thus the coefficient matrix for any rational unit branch specializes to the indicated finite-field matrix. The singular matrix uses the two zero conditions at each root.

Each enumerated coefficient matrix has full column rank. An augmented pivot gives a contradiction over characteristic zero. Otherwise any rational solution of that branch has \(p\)-integral coefficients by a unit minor and integral right-hand side, and reduces to the unique vector computed. At any \(s\) with \(ae\ne0\), its \(X\) is recovered from \(S\). The norm identity must hold, and \(\delta(648^2+648^2CX)\) must be a square in \(\mathbb F_p\), including zero. Indeed the corresponding rational polynomial is a square over \(\mathbb Q\); at an integral evaluation with integral value its square root is \(p\)-integral. The program tests these necessary conditions for every residue until a witness is found.

| Prime | Augmented-rank contradictions | Third-factor nonsquares | Negative auxiliary degree | Surviving branches |
|---|---:|---:|---:|---:|
| 1009 | 11,549 | 58 | 9 | 3 |
| 1033 | 6,815 | 60 | 9 | 3 |

The number of local branches can differ between primes. In both replays the only survivors are mask 0 and degree two (\(t\)), mask 0 and degree six (\((t+6)(t+8)(t+14)\)), and mask 112 and degree two (\(4(t+2)\)). The verifier compares the entire coefficient vector of \(S\) to each named section. Each section is already known to exist over \(\mathbb Q\), so in its mask and degree it must occupy a surviving branch. There is exactly one branch in each such case. The unique lifts of the two local signs and full column rank imply that no further rational solution can occupy it. This proves completeness.

All computations use bounded exact integer arithmetic modulo the stated prime. The receipt records each ordered-branch transcript digest. The source recomputes the full set of systems, contradictions and evaluation witnesses. W122 supplied the marked Pell construction and the S-unit degree-bound method in its earlier families. W100 derived the resonant parametrization and specialized both the Riemann–Hurwitz bound and split quadratic norm equations to this complete classification. W403 independently checked the local lifting argument and degree bound.
