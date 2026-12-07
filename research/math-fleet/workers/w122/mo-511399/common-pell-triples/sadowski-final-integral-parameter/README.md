# Integral points on the last affine rank-growth parameter curve

For a positive integral Sadowski parameter \(t\), with \(u^2=33t^2+46t+17\), the extra rational input \(x=-1/4\) occurs if and only if \(t=4\). This removes the previous exponent-12,500 bound for this last parameter cover. Together with the [three nonconstant affine covers](../sadowski-recurrent-affine-rank-growth/README.md), the only positive integral parameter on any of the four new rank-growth covers is \(t=4\).

Write \(s^2=3t+4\). Any rational \(s,u\) are integers when \(t\) is integral. The map \((s,u)\mapsto(X,Y)=(33s^2,99su)\) gives an integral point of
\[
E:\quad Y^2=X(X^2-126X+4257).
\]
The complete affine integral point list, with nonnegative ordinate, is
\[
(0,0),(3,108),(33,198),(43,172),(49,154),(64,136),
(75,180),(99,396),(129,774),(528,10692),(1419,51084).
\]
Negating each ordinate supplies all signs. Only \(X=528\) has \(X/33=s^2\) with positive integral \(t=(s^2-4)/3\). This gives \(s=4,u=27\). The resulting original positive model is Sadowski's known \((1,55,276)\).

## Complete group and heights

The previous packet proves rank two, 2-isogeny images of orders eight and two, and exactly one nonidentity rational torsion point \(T=(0,0)\). Set \(A=(3,108)\), \(B=(99,396)\). Their classes and the torsion class in the isogeny descent are \(3,11,473\), independent in \(\mathbb Q^\times/\mathbb Q^{\times2}\). The following argument saturates the whole lattice, including any hypothetical odd index.

For a finite point write \(X=n/d\) in lowest terms, \(d>0\), and \(H=\max(n,d)\). The quadratic \(X^2-126X+4257=(X-63)^2+288\) is positive, so \(n\ge0\). The duplication polynomials are
\[
F=(n^2-4257d^2)^2,\qquad G=4nd(n^2-126nd+4257d^2).
\]
They satisfy \(H^4/512\le\max(F,G)\le4258^2 H^4\). For \(X<1\) the numerator suffices; for \(1\le X\le50\) or \(X\ge80\), use \(|1-4257/X^2|^2\). On \([50,80]\) the denominator divided by \(n^4\) is at least \(1152/80^3>1/512\).

On a double, the primitive numerator is a square by the elementary isogeny descent. It is a unit at 11 and 43: in the preimage, if the numerator is a unit at such \(p\), \(F\) is a unit; if it is a multiple of \(p\), the denominator is a unit and \(v_p(F)=2,\ v_p(G)\ge2\) since \(v_p(4257)=1\). When doubling the resulting point, neither 11 nor 43 can divide the gcd. At 3 one has \(v_3(\gcd(F,G))\le4\), since \(4257/9\equiv2\bmod3\). At 2 there is nothing to check unless both primitive coordinates are odd. Then
\[
4(n^2-126nd+4257d^2)=(2n-126d)^2+1152d^2
\]
has valuation at most seven by its two terms' opposite valuation parities. At any other odd prime a common zero with \(nd\ne0\) forces \(n^2=4257d^2\) and \(n^2-126nd+4257d^2=0\), hence \(p\mid126^2-4\cdot4257=-1152\). The cases \(nd=0\bmod p\) add only prime divisors of \(4257=3^2\cdot11\cdot43\). Thus \(K=2^7 3^4\) bounds the gcd for every doubling whose input is itself a double.

Use the height convention \(\hat h(P)=\frac12\lim_{j\to\infty}4^{-j}\log H(2^jP)\). Telescoping gives
\[
\log H(2R)\le8\hat h(R)+\tfrac13\log(512K).
\]
For an arbitrary \(R\) the global archimedean upper duplication bound also gives \(\hat h(R)\le\tfrac12\log H(R)+\tfrac16\log(4258^2)\). Six exact doublings of \(A,B,A+B,A-B\) give maximum-coordinate bit lengths 10920, 4660, 5684, 25476. The remaining logarithmic error on \(2\hat h(64P)\) is less than \(17/3\) in either direction by the preceding bounds. The verifier returns enclosures in millionths, yielding \(\hat h(iA+jB)\ge(i^2+j^2)/8\) by the two positive principal minors of the Gram matrix minus \(I/8\).

In every free-lattice coset modulo \(A,B\) take a representative with coordinates in \([-1/2,1/2]^2\). Convexity bounds its height by \(\frac14\max(\hat h(A+B),\hat h(A-B))<0.54\). For such \(R\), \(H(2R)<14000\), as verified even using \(e^{12.96}<2.72^{13}\). A rational square abscissa in this range is \(a^2/b^2\) with coprime \(a,b\le118\). Test exactly whether \(a^4-126a^2b^2+4257b^4\) is a square. The four possible positive abscissae are \((7/1)^2,(8/1)^2,(19/5)^2,(59/3)^2\). Their absolute point signs are attained by \(2B,2A+2B,2A+4B,2A\), respectively. Thus \(2R\) belongs to twice the known subgroup. If \(2R=O\) or \(2R\) is twice a known point, the remaining difference is in \(E[2](\mathbb Q)\). The torsion root \(X=0\) itself cannot be such a double, since \(4257\) is nonsquare. This proves \(E(\mathbb Q)=\langle A,B\rangle\oplus\langle T\rangle\).

## A real-period reduction on the rational 2-isogenous curve

The rational isogeny with kernel \(O,T\) has abscissa \(X'=Y^2/X^2=X-126+4257/X\) and ordinate \(Y'=Y(4257-X^2)/X^2\). Its target is \(E': Y'^2=X'(X'^2+252X'-1152)\), with three real roots \(e_1=-126-\sqrt{17028}, e_2=0,e_3=-126+\sqrt{17028}<5\). Since \(E(\mathbb R)\) is connected, its image is in the real identity component. The positive real period \(\omega\) for \(dX'/(2Y')\) is
\[
2R_F(e_3-e_1,0,e_3-e_2).
\]
The absolute logarithm of an exterior abscissa \(x'\) is \(R_F(x'-e_1,x',x'-e_3)\le1/\sqrt{x'-e_3}\). For the nonzero word \(P=iA+jB+\epsilon T\) let \(\delta\) be the distance to an integer of the normalized logarithm of \(2\phi(P)\). It is nonzero since \(\phi\) has finite kernel and the free generators are independent. The undoubled representative has distance at least \(\delta/2\), hence
\[
 X\le132+\left(\frac{2}{\omega\delta}\right)^2 .
\]
The endpoint \(x'=e_3\) is irrational. When \(X\) is integral and positive, \(H=X\), so \(M=\max(|i|,|j|)\) satisfies \(M^2\le4\log X+24\).

For completeness take an initial coefficient bound \(M<10^{350}\) from David's explicit theorem. Use the two rational points \(2\phi(A),2\phi(B)\) and one real period. Their canonical heights are \(8\hat h(A),8\hat h(B)<8\). Translating \(X'\) by 84 gives a rational integral short equation, with coefficients \(-22320,1282176\); its \(h_E=\max(1,h(a/4,b/16),h(j))<200\) by the rational invariant formula. In the appendix's period convention the relevant real period is \(2\omega\), so the absolute linear form is \(L=2\omega\delta\). The area denominator in its parameter choice is invariant under a unimodular change to a fundamental period basis. For each selected logarithm including the period, the area term is at most \(3\pi\sqrt{(e_3-e_1)/(e_3-e_2)}<80\), by bounding the two real and imaginary AGM factors between their inputs. Thus \(A_0=A_1=A_2=1000,\ \mathcal E=e\) are admissible.

In the notation of the cited appendix, \(c_4=2.9\cdot10^{24}4^{18}4^{57.3}1000^3<10^{81}\). Choose \(B_0=\lceil e^{1000}\rceil(8M+8)\), which also bounds the integer period coefficient of the nearest logarithm representative. If \(M\ge10^{350}\) put \(z=\log M\). Then \(\log B_0+1<3z\), \(\log\log B_0+1+h_E<z\). For \(|L|<1\), the bound \(X\le132+16/|L|^2\) gives \(M^2\le45-8\log|L|<45+24c_4 z^5\). For \(|L|\ge1\) one already has small \(X\). At \(M=10^{350}\) the former bound is false and \(M^2/(\log M)^5\) increases thereafter. This applies the theorem directly to the rational isogenous points, irrespective of the finite index of their subgroup on the target curve. [Stroeker and Tzanakis, Appendix, pp. 16–18](https://users.math.uoc.gr/~tzanakis/Papers/Acta94-v2.pdf#page=18).

The verifier encloses the irrational roots, real period and both normalized doubled logarithms by directed integers with 1,200 decimal digits. The period satisfies \(1/\omega<3\), and the two absolute normalized values begin \(0.1270075171100966142778881,\ 0.3622854183481606238695194\). It reuses the Carlson duplication and positive Taylor remainder from the [complete split-curve verifier](../eleven-five-mark-classes/README.md), supplying intervals for the roots. The lattice proposal uses floating arithmetic only to choose integer row operations. It then verifies determinant \(\pm1\) and the exact positive successive Gram determinant bounds. At scale \(C=10^s\) and coefficient bound \(H=10^h\), all nonzero words have normalized distance exceeding \(H/C\): otherwise the associated three-dimensional lattice vector would have squared length at most \(11H^2\), excluded by those Gram bounds. With \(D=\lceil1/\omega\rceil=3\) this gives \(X\le132+(2DC/H)^2\). The safe integer update is \(\lfloor\sqrt{3\,\mathrm{bitlength}(X)+24}\rfloor\).

The certified \((s,h)\) are \((1080,350),(25,4),(13,2)\), reducing \(M\) to 120, 21, and finally 16. Exact rational group arithmetic tests all \(2\cdot33^2=2178\) signed words with torsion. It returns the displayed eleven abscissae. This is an all-height classification of this nonsplit rational curve and the stated parameter question. It does not enumerate isolated extra inputs of a different functional form on other Sadowski fibers.

Run `node verify.mjs` from this directory. The verifier works over integers and directed intervals, with no computer algebra system dependency.
