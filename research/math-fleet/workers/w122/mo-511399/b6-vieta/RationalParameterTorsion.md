# Rational parameters with polynomial Pell units in the Chebyshev coefficient family

For \(B\in\mathbb Q\setminus\{0,2,-2\}\), set \(D_B(t)=(t-B)(t^3-3t-B)\). There exist \(U,V\in\mathbb Q[t]\) with \(V\ne0\) and \(U^2-D_BV^2\in\mathbb Q^\times\) **if and only if \(B\in\{-18,-6,6,18\}\)**. The least possible degree of \(U\) for a nonzero constant norm is nine at \(B=\pm6\) and six at \(B=\pm18\). The coefficient family thus has precisely two positive rational parameters of this type. The W122 worker found \(B=18\) when searching for positive-input constructions and explicitly constructed its degree-six unit. This proof exhausts all rational parameters.

## From the quartic to a marked elliptic curve

On \(z^2=D_B(t)\), put \(M=B(B^2-4)\), \(x=M/(t-B)\), \(y=Mz/(t-B)^2\). Expanding in \(t-B\) yields
\[
 y^2=x^3+3(B^2-1)x^2+3BMx+M^2.
\]
The rational point \((B,0)\) on the quartic goes to the elliptic origin, and the two branches at infinity go to \(P=(0,M)\) and \(-P\). Under \(X=x+B^2-1\) the equation becomes
\[
 y^2=X^3+\alpha X+\beta,\qquad
 \alpha=-3(2B^2+1),\quad \beta=B^4+10B^2-2 .
\]
Its discriminant is \(-432B^2(B^2-4)^3\). In particular every parameter in the statement gives a nonsingular elliptic curve.

A polynomial unit \(U+Vz\) of nonzero constant norm has no finite zero or pole. Its divisor is \(m(P)-m(-P)\) up to sign, with \(m=\deg U>0\). Indeed its norm identity forces \(\deg U=\deg V+2\); its highest terms add on one branch and cancel on the other. Thus \(2P\) is torsion and its order divides \(m\). Conversely, when \(m(2P)=O\), the degree-zero divisor \(m(P)-m(-P)\) is principal. Its divisor and supporting points are rational, so a rational generator can be chosen over \(\mathbb Q\), for example by the elliptic group-law construction of a function for a principal divisor. It has no finite poles. The smooth affine quartic's coordinate ring is \(\mathbb Q[t,z]/(z^2-D_B)\), so the generator is \(U+Vz\) and its conjugate product is a nonzero constant. This proves the assertion about the least degree once the order of \(P\) is known. A constant-norm unit gives a norm-one unit on squaring and dividing by its norm. The least-degree assertion concerns constant norm. [The polynomial-Pell correspondence](https://deepblue.lib.umich.edu/bitstream/handle/2027.42/100026/zscherr_1.pdf)

## Exhaustion of the orders

Mazur's theorem bounds the order of a rational torsion point by the list \(1,2,\ldots,10,12\). Evaluate the ordinary division polynomial \(\psi_k\) at \(X=B^2-1,y=M\) on the short Weierstrass model. In characteristic zero a finite point is killed by \(k\) precisely when \(\psi_k\) vanishes there. The following table removes nonzero integer constants and the factors \(B\) and \(B^2-4\), since these cannot vanish on the nonsingular family. Set \(s=B^2\). [Mazur's theorem, MIT lecture 24](https://ocw.mit.edu/courses/18-782-introduction-to-arithmetic-geometry-fall-2013/f37bbbd7fb8c7ee4e077cc5aa1d2a220_MIT18_782F13_lec24.pdf) · [Division-polynomial formulas, MIT lecture 5](https://math.mit.edu/classes/18.783/2025/LectureNotes5.pdf)

| \(k\) | Primitive residual polynomial in \(s\) | Positive rational \(B\) |
|---:|---|---|
| 1–4 | \(1\) | none |
| 5 | \(5s+108\) | none |
| 6 | \(s+108\) | none |
| 7 | \(7s^2+2376s-11664\) | none |
| 8 | \(s^2+864s-11664\) | none |
| 9 | \(s^3+1908s^2-58320s-419904\) | \(6\) |
| 10 | \(5s^4+19008s^3-1283040s^2-30233088s+136048896\) | none |
| 12 | \(s^5+12204s^4-2869344s^3-400588416s^2+5033809152s-44079842304\) | \(18\) |

The [verifier](rational-parameter-torsion.cjs) forms each \(\psi_k(P)\) as an integer polynomial by the standard recursion. Every removed content, power of \(B\), power of \(B^2-4\), and residual coefficient is in the [replay data](rational-parameter-torsion.json). For each nonconstant residual \(F(B)\), its reduced rational roots \(a/b>0\) satisfy \(a\mid F(0)\) and \(b\) divides its leading coefficient. Enumerating those divisors and evaluating \(b^{\deg F}F(a/b)\) gives exactly 625 candidates across the seven polynomials. Only the two displayed values vanish. Evenness recovers their negatives. A second routine uses rational chords and tangents to check the exact orders \(9,12\) at the four parameters and covers eight further controls.

The orders of \(2P\) are therefore \(9\) and \(6\). The classification selects parameters for the polynomial-unit construction. Determining a specialization with six distinct positive integral inputs on the original cubic remains a separate question.

~~~sh
node rational-parameter-torsion.cjs
~~~
