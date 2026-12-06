# A uniform all-degree branch on the higher affine pencils

Use the [higher affine constructions in b25f2a9d](https://github.com/tharunekam/math-work/commit/b25f2a9d2defeef11b038cd08dc1ce3f130558ca). Put \(M=mv^2,\ r=u/v,\ A=Ma,\ B=Mb,\ C=Mc\), and \(H=x/M\). The admissible coprime positive ratios have \(u>v,\ mv\mid2\), so \(v=1\) or \(2\). The normalized model is
\[
 B=pA+o,\qquad p=(r+1)/(r-1),\quad o=2/(r-1),\qquad
 C=A+B+r^2AB .
\]
Its three distinguished positive constant inputs are \(1,(r+1)/2,r^2\) on parameters where the required Pell product \(G=LM\!'\) is square, with \(L=1+(r+1)B/2,\ M'=r^2 B-2r\).

Suppose an eventually positive polynomial \(H(A)\in\mathbb Q[A]\) yields square products infinitely often on those integral-coefficient pencils. If \(1+AH,\ 1+BH\) each have just the common odd root \(A=-1\), the only possibilities are \(H=1\), and \(r=2,\ H=13+48A+36A^2\). This covers every degree and imposes no bound on \(u\).

Indeed \(1+AH=(1+A)U^2,\ 1+BH=p(1+A)V^2\). Normalization at \(A=0\) gives the first square constant and at \(B=0\) the second. Subtracting the weighted equations gives \((1+z)U^2-zV^2=1\), where \(z=pA/o=(r+1)A/2\). The Laurent-unit argument in [the three-mark calculation](ThreeMarkPolynomialInputs.md) gives \(U=\pm T_j(\sqrt{1+z})/\sqrt{1+z}\) for an odd positive \(j\). The degree of \(H\) is even. The same four-points-at-infinity argument shows that the original product must be a square or \(G\) times a square up to a rational scalar.

The \(G\) class is impossible. At \(M'=0\) one has \(B=2/r,\ A=-2/[r(r+1)],\ C=-2/(r+1)\). Since the first two factors multiply to \(p(1+A)^2U^2V^2\), \(1+CH\) would have to vanish there. Consequently
\[
 U^2=\frac{1-A/C}{1+A}=\frac{r+1}{r+2}=\frac{u+v}{u+2v}.
\]
For \(v=1\), numerator and denominator are coprime consecutive integers greater than one. For \(v=2\) they are coprime odd integers differing by two. Neither can be a rational square ratio.

Thus \(p(1+CH)\) must be a square, since the input gives actual rational square values. At \(x=\sin(\pi/j)\), a nonzero zero of \(T_j\) for \(j\ge3\), one has \(A=-2\cos^2(\pi/j)/(r+1)\). If \(r^2\cos^2(\pi/j)>(r+1)/2\), then \(-o/p<A<-1/r^2\), giving \(B>0,\ 1+r^2A<0,\ 1+CH=-B(1+r^2A)/A<0\). This is impossible. For \(j\ge5\) the inequality holds at the smallest allowed \(r=3/2\) and remains strict thereafter, since \(r^2/(r+1)\) increases. For \(j=3\) it holds whenever \(r\ge3\). Among the remaining ratios \(3/2,2,5/2\), the first and third give the nonsquares \(42975/4,\ 294343/36\) respectively for \(p(1+CH)\) at \(A=1\). At \(r=2\) the displayed quadratic instead gives \(1+CH=3(12A^2+14A+3)^2\). The case \(j=1\) is \(H=1\).

## Low-degree mixed formulas on thirteen normalized conics

Write \(\beta=(r+1)^2/(4r),\ \gamma=2r^2/(r+1)\) and consider the conic
\[
 S_1^2=1+\beta A,\qquad T_1^2=1+\gamma\beta A .
\]
These are the two linear Pell factors divided by their common value at \(A=0\). Hence these conics apply to the Pell subsequences where that normalization gives two rational squares. Other square-class twists require their own calculation.

For each of
\[
 r=3/2,\,2,\,5/2,\,3,\,7/2,\,4,\,5,\,11/2,\,6,\,7,\,8,\,9,\,10,
\]
the only positive regular formulas of pole order two on this conic that give a generic square product, allowing order zero as well, are the three constants \(1,(r+1)/2,r^2\). The same list is complete for any polynomial of total degree at most two whose pole order is even and which works on infinitely many positive integral Pell specializations. In particular at \(r=2\) the separate quadratic in \(A\) has pole order four.

The [checker](verify-higher-mixed-quadratics.mjs) parameterizes the conic by \(z=(T_1-1)/(S_1-1)\), giving a common denominator \(D=z^2-\gamma\). It enumerates all numerators in \(H=P/D^2\), \(\deg P\le4\), that could give a square-function identity. As in [the full conic proof](FullConicInputs.md), odd roots of the first factor can occur only at \(A=-1,-2/(r+1),-1/r^2\). The checker factors each complete fiber by testing which of \(S_1^2,T_1^2,T_1^2/S_1^2\) are rational squares. Two independent radicals give an irreducible quartic; a quadratic residue gives the two conjugate pairs, and two residues give four rational points. Conditions at the four points with \(A=0\) determine the square part, up to one parameter when the odd support is empty. In the latter case the second factor either has an odd zero at a listed common intersection, or its numerator is a square up to scalar. Both alternatives are exhaustive and are tested separately. Nonzero common parameter gcds are reduced to their squarefree parts, including the zero root. Finally the exact full polynomial identity checks every candidate. There were 485 distinct candidate numerators summed over the thirteen conics, including the zero function once on each. No unresolved parameter system remained.

~~~sh
node verify-higher-mixed-quadratics.mjs
~~~
