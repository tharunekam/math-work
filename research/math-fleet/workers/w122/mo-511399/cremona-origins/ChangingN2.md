# All positive inputs for the second varying-parameter curve

The product \((x+1)(47x+1)(3834970312x+1)\) is a square for exactly four positive integers \(x\).

| \(x\) | Positive square root |
|---:|---:|
| 24 | 50,968,705 |
| 48 | 142,680,769 |
| 137 | 683,319,420 |
| 81,595,112 | 312,914,832,124,314,945 |

The four inputs were already known. This proves their completeness at every height. The triple has \(n=2\) in the [varying family](../b18-unit/ChangingFamily.md). The earlier [specialization receipt](../projective-grids/free-chebyshev-receipt.json) records the four witnesses and an incomplete whole-fiber attempt. The \(n=1\) specialization has exactly five, as shown in the [earlier archive](../sadowski-special-fibers/PublishedExamples.md).

## Reduction to 36 sequences

Write \(1+a_i x=d_i z_i^2\) with positive squarefree \(d_i\), where \((a_1,a_2,a_3)=(1,b,c)\), \(b=47,\ c=3834970312\). A prime in \(d_i\) occurs in some other factor, hence divides the corresponding coefficient difference. The distinct prime supports of \(b-1,c-1,c-b\) are respectively \(\{2,23\}\), \(\{3,47,27198371\}\), and \(\{5,7,37,43,61,1129\}\). Enumerate \(d_1,d_2\) on their supports, put \(d_3=d_1d_2/\gcd(d_1,d_2)^2\), and check its support. Requiring a common \(x\) in the three equations modulo \(64,81,125,49,1369\) leaves 16 square-class triples. The verifier includes further redundant small local checks.

For the first twelve classes in the certificate, put
\[
 U=47x+24,\qquad D=47d_3,\qquad
 V=\sqrt{(1+x)(1+47x)/d_3}.
\]
Then \(U^2-DV^2=23^2\). For the other four classes, \(d_1=81595113\). Use the other two coefficients and put
\[
 U=2bcx+b+c,\qquad D=bc\,d_1,\qquad
 V=2\sqrt{(1+bx)(1+cx)/d_1}.
\]
Now \(U^2-DV^2=(c-b)^2\). This second equation has the norm-one unit \(7669940623+2\sqrt{14706997290086407032}\). The first twelve classes include a unit whose real coefficient has 8,374,516 binary digits.

Write \(K=23\) or \(K=c-b\) for the positive square root of the norm, and \(\epsilon=P+Q\sqrt D\) for the respective norm-one unit. Every solution with positive \(U\) and nonnegative \(V\) has a reduced seed \(u+v\sqrt D\) in \([K,K\epsilon)\), multiplied by \(\epsilon^j\) for an integer \(j\ge0\). Thus \(K\le u<KP\). With \(g=\gcd(u,v)\), one has \(g\mid K\). For \(v>0\), set \(u'=u/g,\ v'=v/g,\ m=(K/g)^2\). Then \(v'\) is coprime to \(m\) and \(u'\equiv z v'\pmod m\) for a root \(z^2\equiv D\pmod m\). The reduced rational \(((u'-zv')/m)/v'\) differs from \((\sqrt D-z)/m\) by \(1/[v'(u'+v'\sqrt D)]<1/(2v'^2)\). Legendre's criterion therefore places it among the convergents. The [continued-fraction enumeration](../projective-grids/balanced-pell-orbits.mjs) checks the congruence roots and covers denominators beyond \(KP\), including \((K,0)\) separately. It gives 32 sequences on the first twelve classes, and one per class on the last four.

## An index bound independent of any group basis

For \(U_0=bcx,\ V_0=bcy\), the roots of the monic model are \(-b,-c,-bc\). Set \(S=b+c+bc=184078575023,\ X=9U_0+3S,\ Y=27V_0\). Then \(Y^2=X^3+AX+B\), where
\[
 A=-858903348728706646682043,\qquad
 B=305904934427894644679684380112793642.
\]
Direct substitution gives \(0<\Delta=-4A^3-27B^2<8\cdot10^{69}\). Theorem 1 of Hajdu and Herendi bounds \(\log\max(|X|,|Y|)\) by
\[
 5\cdot10^{64}c_1\log(c_1)(c_1+\log c_2),\quad
 c_1=\tfrac{32}3\sqrt{\Delta}(8+\tfrac12\log\Delta)^4,\quad
 c_2=10^4\max(16A^2,256\Delta^{2/3}).
\]
In particular \(\log\Delta<162,\ c_1<10^{44},\ c_2<10^{54}\), so the bound is less than \(10^{156}\). In both coordinates \(U+V\sqrt D\le2U<X\) for \(x\ge0\) and \(\epsilon>e\). Hence \(j<10^{156}\). [Hajdu and Herendi, Theorem 1](https://math.unideb.hu/sites/default/files/inline-files/ellracuj.pdf#page=2)

## Modular certificate

Initially sieve \(j\bmod 720720\). For each listed modulus form the allowed values of \(U\) from residues of \(x\) that satisfy all three square-class equations. Iterate the Pell multiplication on pairs until it returns to the seed and check that the period divides 720720. Intersecting the allowed index residues empties 28 sequences. The remaining eight have only residues represented by \(0,1,-1\).

For each surviving residue \(r\bmod L\) and each certified prime multiplier \(q\), test all \(q\) possibilities \(r+tL\) against the listed primes. Closing the finite-field cycle proves periodicity modulo \(qL\). Only \(t=0\) survives. The eight sequences each have 77 lifting steps, using 4,427 prime tests in total, and reach the same 165-digit modulus \(L>10^{164}\). A nonnegative index below \(10^{156}\) must therefore equal one of the retained representatives 0 and 1. Substitution into the original integer product gives the four rows above and the control \(x=0,y=1\).

Run the verifier from this directory with the repository's shared Pell module available.

~~~sh
node complete-changing-n2.mjs
~~~

[Verifier](complete-changing-n2.mjs) · [Certificate](changing-n2-certificate.json)
