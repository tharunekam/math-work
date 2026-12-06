# All polynomial abscissas at resonant height 25

For the \(h=5\) family of ResonantSquareHeight.md, the rational polynomial abscissas over \(\mathbb Q(T)\) are exactly zero and the four known sections
\[
 25,\quad V=gu_{-2},\quad R=\frac{gw}{25E},\quad U=gu_{-3}.
\]
Their degrees are respectively \(0,6,6,10\). Together with ResonantSaturatedFibers.md this gives exactly four positive integral abscissas in the saturated marked subgroup on every sufficiently large eligible integer fiber. Any further positive integral input on such a fiber increases the rational rank to at least four.

## Uniform degree bound for every fixed odd h

For \(A,E,C\) of degrees \(2,2,2h\), the square-root cover and function \((u-v)/(u-w)\) from ResonantH3AllPolynomialSections.md again have degree at most four for the cover and vanishing order \(e_\infty(d+2)\) for the function at an appropriate infinity. Here \(\deg(C(E-A))=2h+2\), and the three radicands have degree \(d+2h+4\). The finite base ramification and unit places are among the zeros of \(AEC(E-A)(C-A)(C-E)\). There are at most \(6h+2\) such finite places: the sum of the six degrees is \(6h+6\), and each of the two roots of \(A\) is a root of \(C-E\), while each of the two roots of \(E\) is a root of \(C-A\). At \(A=0\) one has \(N=-1\) and \(C=E\); at \(E=0\) the recurrence calculation in ResonantGenericRankAndCharts.md gives \(C=A\). These four distinct roots are simple in \(A,E\). Including infinity and applying Riemann–Hurwitz as before gives
\[
 d+2\le 4(6h+1),\qquad d\le24h+2 .
\]
Negative constant abscissas and odd degrees are excluded by the negative sign of the cubic product on a real tail. The constant classification \(0,h^2\) is proved in ResonantGenericRankAndCharts.md.

## One-prime certificate at h=5

Put \(s=12T,\ a=s^2-144,\ e=s^2-169,\ A=a/3600,\ E=e/625,\ g=120\). Define \(C\) by the existing signed Pell recurrence. If \(X\) has positive even degree \(d\le122\), write
\[
 (aX+3600)(eX+625)=\delta Y^2
\]
with \(\delta\) monic and squarefree of even degree. Its leading constant is a square and every odd root must be a collision \(C=A\) or \(C=E\). Write \(S=2aeX+625a+3600e,\ P=2Y,\ K=ae\delta,\ D=625a-3600e\). Then \(S^2-KP^2=D^2\). The degree, Laurent expansion, four prescribed values of \(S\), and simple-root/derivative conditions at the two roots of \(D\) are exactly those derived in ResonantH3AllPolynomialSections.md with these constants. In particular \(D\) is proportional to \(119s^2-20736\), irreducible over \(\mathbb Q\).

We work at the prime 389. The monic collision polynomial \((C-A)(C-E)\) has \(389\)-integral monic normalization, and its squarefree reduction has nine monic irreducible factors. In constant-coefficient-first order these are

| Degree | Coefficient lists modulo 389 |
|---|---|
| 1 | \([12,1], [13,1], [376,1], [377,1]\) |
| 2 | \([284,0,1], [37,339,1], [37,50,1]\) |
| 4 | \([197,0,297,0,1]\) |
| 6 | \([374,0,95,0,335,0,1]\) |

The verifier reconstructs \(C\) from the recurrence in \(\mathbb F_{389}[s]\), verifies the exact product, squarefreeness and the Frobenius irreducibility tests. The recurrence uses only units in this characteristic, including the leading coefficient of its exact division by \(2N\), so it gives the reductions of the rational coefficient polynomials at their genuine degrees. Every possible rational monic squarefree divisor has integral coefficients at 389 by Gauss's lemma. Its factor set reduces to one of the 256 even-degree selections above. Each such selection uniquely lifts to a monic divisor of the normalized collision polynomial over \(\mathbb Z_{389}\), by the simple-factor form of Hensel's lemma. This allows extra selections that may never be rational and identifies the rational lifted \(\delta\) uniquely whenever it exists. The selection \(\delta=ae\) is impossible by the polynomial-part identity \(S=aeP\).

Modulo 389 the roots of \(D\) are \(1,-1\), distinct and prime to each candidate \(K\). The verifier imposes the singular branch at both roots together, and all possible pairings of unit square-root values with their first derivatives. As in the height-9 proof these are specializations of \(389\)-integral local data for every rational solution. A unit minor in a full-column-rank system gives integral candidate coefficients. An extra augmented pivot, a failed norm, or a nonsquare \(\delta(1+CX)\) excludes the branch rigorously. The surviving coefficient vectors of \(S\) are checked in full. The only surviving degree and mask pairs are \((6,0)\) for \(V\), \((10,0)\) for \(U\), and \((6,496)\) for \(R\), numbering bits in displayed factor order. Each is realized by its previously proved rational section. Uniqueness of \(\delta\), the simple lifted local signs, and the nonzero linear-system minor give uniqueness over characteristic zero. Thus all 61 positive degrees and all twists are covered.

Run verify-resonant-h5-all-polynomial-sections.cjs with Node.js to reproduce the complete receipt. Each included integer calculation modulo 389 is exactly representable. The receipt includes the hash of the ordered list of every branch outcome and its first exclusion witness.

W122 supplied the marked construction, the square-root cover degree argument in earlier families, and the height estimates for saturated subgroups. W100 derived the resonant family, solved the two polynomial norm problems at heights 9 and 25, and proved the saturated-fiber implication using the diverging real period.
