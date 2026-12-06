# Twelve specializations of the h = 3 square-height family

For the resonant family in ResonantSquareHeight.md set h=3 and use the twelve T values below. The arithmetic here certifies full rational Mordell–Weil rank three at four fibers, bounds the rank at eight more, and certifies every positive integral input up to the stated heights. The earlier independent all-height norm argument for T=19 remains the complete answer on that fiber.

| T | Rational rank | Positive-input search bound |
|---:|:---:|:---|
| 19 | 3–4 | all positive integers |
| 62 | 3 | 10^1000 |
| 100 | 3 | 10^1000 |
| 143 | 3 | 10^1000 |
| 181 | 3–6 | 10^10000 |
| 224 | 3–6 | 10^10000 |
| 262 | 3–4 | 10^10000 |
| 305 | 3–5 | 10^10000 |
| 343 | 3–5 | 10^10000 |
| 386 | 3–4 | 10^1000 |
| 424 | 3–5 | 10^10000 |
| 467 | 3 | 10^10000 |

Every indicated input range contains precisely the four previously constructed positive marks. The adjoining receipts give every coefficient and every surviving integer in decimal. No entry with a finite input bound asserts a determination beyond it.

## Rational rank

Write the coefficient triple as a,b,c. The monic model has roots −bc,−ac,−ab and receives a chart point (x,y) as (abc x,abc y). Its full rational two-torsion has order four. In full two-descent, a rational point maps to the classes of its first two coordinate differences. The product of all three classes is trivial. At a torsion point the vanishing coordinate is replaced by the product of the other two differences. All classes are supported on −1 and primes dividing 2abc(a−b)(a−c)(b−c). Indeed at any other prime, poles have common even order and at most one coordinate difference has positive valuation, which must then be even.

The verifier takes both coordinate classes as independent signed binary variables before imposing local conditions. For each of the bad places it enumerates local Kummer classes of actual points, recording either an explicit torsion point or an integer abscissa whose three coordinate differences have square product in the completion. Sign at the real place, valuation parity and unit square class at an odd prime, and valuation parity with the odd unit modulo 8 at 2 determine these tests. The local images have dimensions 1 at infinity, 2 at odd primes, and 3 at 2. At infinity the smooth real curve has two components. At a finite place the compact one-dimensional local group has multiplication-by-two index equal to its rational two-torsion size divided by the local absolute value of 2. Thus reaching the recorded dimension certifies the whole local image. Imposing every annihilating local binary character gives the reported global condition matrix. Its nullity less two bounds the rational rank.

For an independent lower bound the verifier checks all 26 nonzero ternary coefficient words on three marked rational points. At each good prime it enumerates the finite curve and the image of multiplication by three. Every word fails local divisibility at some recorded prime. A separate good reduction away from 3 has order prime to 3 and hence excludes rational 3-torsion. The images of the three points are therefore independent in E(Q)/3E(Q), which has dimension equal to the rational rank in these examples. The witnesses and binary elimination rows can be replayed with verify-resonant-specialized-ranks.mjs.

## Bounding every integral square class

Let X be the stated positive bound. Use the established originalClasses enumeration for the three squarefree parts of 1+ax, 1+bx, 1+cx. On each class and the first coefficient pair one obtains H²−D V²=K² with K=b−a, D the positive squarefree part prescribed by the product of ab and the first two square classes, and H=2abx+a+b. Thus 0<H≤2abX+a+b. The split case D=1 follows by factoring K² as (H−V)(H+V). For nonsquare D take V>0 and g=gcd(H,V). Then g divides K. Put H′=H/g, V′=V/g and m=(K/g)². V′ is invertible modulo m, since a prime dividing V′ and m would also divide H′. The unique residue z=H′/V′ mod m satisfies z²≡D mod m. The existing congruenceLines routine enumerates exactly these congruences, including m=1.

The fraction A/C=(H′−zV′)/(mV′) is reduced with C=V′. Its distance to (√D−z)/m is exactly 1/[C(H′+√D C)], strictly below 1/(2C²) since D≥2. Legendre's criterion makes it a regular continued-fraction convergent, including a potentially negative initial quotient. Inspect all convergents up to gC≤2abX+a+b. Denominators are nondecreasing and subsequently strictly increase. With k counted from zero, the convergent matrix determinant identity gives (mAₖ+zCₖ)²−D Cₖ²=(−1)^(k+1)m Qₖ₊₁, where Qₖ₊₁ is the next signed complete denominator. Thus precisely Qₖ₊₁=(−1)^(k+1) has the required primitive norm m, and every emitted value is checked in the original integer norm equation. The point V=0 contributes H=K. Finally recover x, check positivity and integrality, and verify all three prescribed square classes using exact integer square roots. These tests use unrestricted integer arithmetic in the continued fractions. The data report candidate counts separately from the final four solutions.

W122 supplied the original Pell construction, finite square-class filter and balanced continued-fraction machinery. W100 derived and ran the bounded enumeration and local rank certificates. The modulo-three independence check is separate from the two-descent. Results here concern the listed specializations.
