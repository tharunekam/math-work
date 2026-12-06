# Fixed and moving inputs on the primitive three-mark pencil

Write \(a=n,\ b=3n+1,\ c=24n^2+12n+1\), \(L=6n+1,\ M=9n+4\), and \(G=LM\). For positive integral \(n\) with \(G\) square, this pencil has the four marks
\[
 2,\qquad 3,\qquad 8,\qquad Y=26+192n+288n^2 .
\]
For instance \(n=28\) gives the primitive triple \((28,85,19153)\) and marks \(2,3,8,231194\). The positive pencil, its infinite supply of parameters and its search receipts were established in commit b11d0a4eff8c3dafc780fc08176eaa688a1ed337.

1. Across **all** positive integral \(n\), the only fixed positive rational heights that give a rational square infinitely often are \(2,3,8\).
2. On the indicated Pell parameters, the only rational functions of \(n\) of degree at most four giving positive integral inputs infinitely often are \(2,3,8,Y\).
3. In every degree, the same four square classes below contain every rational function of \(n\) recurring as a positive integral input. In every degree the shared-singleton branch specified below yields exactly \(2,Y\).
4. A rational function of either \(s=\sqrt L\) or \(t=\sqrt M\) of odd degree as a polynomial cannot recur as a positive integral input. In degrees at most two, the only eventually positive such functions recurring are the three constants.

These are statements about formulas on infinite subsets. Individual curves can have additional integral points.

## Fixed heights and the two individual squares

For a fixed positive rational \(h\), put \(F_h=(1+ah)(1+bh)(1+ch)\), treated as a polynomial in \(n\). The linear roots are \(-1/h,-(h+1)/(3h)\). They coincide only at \(h=2\). The discriminant of the quadratic is \(48h(h-2)\). The quadratic meets the first linear root exactly at \(h=3,8\), and meets the second exactly at \(h=8\). At all other positive heights, four distinct roots give a smooth genus-one double cover, with finitely many integral parameters by Siegel's theorem. Denominators of the ordinates are bounded since \(h\) is fixed. At \(h=3\) the product is \(4(1+3n)^2G\). At \(h=2,8\) the products are respectively \([3(1+2n)(1+4n)]^2\) and \([3(8n+1)(8n+3)]^2\).

When \(G\) is square, \(\gcd(L,M)\mid 2M-3L=5\). The shared squarefree part must be 1 or 5. The latter is impossible since \(L\equiv1\bmod3\) and \(5s^2\not\equiv1\bmod3\). Thus \(L=s^2,\ M=t^2\) separately and \(2t^2-3s^2=5\).

## The four square classes

If \(H(n)\in\mathbb Q(n)\) is integral at infinitely many positive integers tending to infinity, it is a polynomial. After polynomial division its polynomial part has bounded denominator and its proper part tends to zero, forcing the latter to vanish. For eventually positive \(H\), write \(F=(1+aH)(1+bH)(1+cH)\). If \(\deg H\) is even, \(\deg F=3\deg H+4\) is even. The biquadratic cover obtained by adjoining square roots of \(G,F\) has four geometric points above infinity when the classes are independent over \(\overline{\mathbb Q}(n)\). Siegel's theorem then gives finiteness. The integral values of \(n,s,t\) and the bounded denominators of the ordinate give integral points after excluding a fixed finite set of primes. Passing to normalization preserves this property for these finite covers of the affine line.

If \(\deg H\) is odd, both double covers defined by \(F\) and \(GF\) must have genus zero for there to be infinitely many integral parameters. Infinity is a branch point of both. Thus \(F\) has exactly one finite odd root, which must be one of the two roots of \(G\), so that \(GF\) also has only one finite odd root. These geometric conclusions determine the square class up to rational constant. At every Pell parameter \(L,M\) are themselves squares. One nonzero successful specialization makes that rational constant a square. In summary the necessary classes are \(1,G\) in even degree, and \(L,M\) in odd degree. Each identity in one of those classes gives rational square ordinates on the entire Pell family.

## Finite polynomial calculation through degree four

Put \(A=1+nH\), \(B=1+(3n+1)H\), \(C=1+cH\). An odd root of \(A\) must lie in
\[
 S_A=\{-1/2,-1/3,-1/8,-1/6,-4/9\},
\]
and an odd root of \(B\) must lie in
\[
 S_B=\{-1/2,0,-3/8,-1/6,-4/9\}.
\]
Indeed it must meet another factor or be a root of \(G\). Intersections of \(A,B\) require \(n=-1/2\). The other intersections are determined by \(c-a=(3n+1)(8n+1)\) and \(c-b=3n(8n+3)\). In particular a root shared by \(A,B\) can only be \(-1/2\).

For degree \(d\) of \(H\), each of \(A,B\) has degree \(d+1\). At every prescribed root the corresponding equation gives the value of \(H\). At the zero \(z\) of its linear coefficient, that factor has value one. If its set of odd roots is \(S\), the normalized expression in \(w=n-z\) is
\[
 \prod_{r\in S}(1-w/(r-z))\,U(w)^2,\qquad U(0)=1 .
\]
Thus a full set of \(d+1\) odd roots determines \(H\) by interpolation. Two factors with empty odd supports are impossible, since normalization makes them both rational polynomial squares, whereas the ratio of their leading coefficients is 3.

* For \(d=1\) one factor has two odd roots. For \(d=2\), either there are three odd roots in \(A\), or \(A=(1-n/r)(1+kn)^2\). An odd root of \(B\) then gives a quadratic equation for \(k\), unless shared at \(-1/2\). If that is the only odd root of \(B\), the all-degree argument below applies.
* For \(d=3\), a support of size four interpolates. Otherwise a nonempty support has size two and leaves \(U=1+kw\). An odd root in the other factor outside this support gives \(k\) directly up to a square root. When the other factor has no odd roots, it must be a quartic square up to scalar.
* For \(d=4\), five odd roots interpolate. A support of size three leaves \(U=1+kw\). An odd root of the other factor gives the same direct test, except when its only odd root is the common root. In that case division by \(n+1/2\) gives a quartic square up to scalar. When both supports have size one and the two roots are different, take \(A=(1-n/r)(1+\ell n+kn^2)^2\). The specified root of \(B\) fixes \(\ell\) as an affine function of \(k\), with at most two choices for that function. A root at zero is evaluated using \(B(0)=1+H(0)\). Dividing \(B\) by its odd linear factor again gives a quartic square up to scalar.

For a quartic \(\sum b_i n^i\), \(b_4\ne0\), put \(R=4b_4b_2-b_3^2\). Matching the top three coefficients of a square forces \(8b_4^2b_1-b_3R=64b_4^3b_0-R^2=0\). The checker computes these two polynomials in the remaining parameter. Their degrees are at most eight, since each \(b_i\) has degree at most two. Exact interpolation at ten integers and Euclidean gcd recover all possible rational roots. Degeneracies with zero leading coefficient belong to the preceding degrees. All possible nonconstant gcds after removing zero roots are linear in these calculations.

The [exact enumerator](verify-three-mark-polynomials.mjs) generates 110 distinct positive-leading candidates of degrees one to four, including 27 quartics. It checks all four square classes by exact rational polynomial square roots. A separate arithmetic test evaluates each candidate at \(n=1,2\). These two evaluations already exclude every rejected candidate-class pair. The only nonconstant survivor is \(Y\), in square class 1. Its three factors are
\[
 (1+2n)(1+12n)^2,\quad
 3(1+2n)(3+12n)^2,\quad
 3(48n^2+28n+3)^2 .
\]

## The common singleton in all degrees

When \(A,B\) each have exactly the shared odd root \(-1/2\), normalization gives \(A=(1+2n)U^2,\ B=3(1+2n)V^2\). The identity \((3n+1)A-nB=2n+1\) becomes
\[
 (3n+1)U^2-3nV^2=1 .
\]
Write \(x^2=3n+1,\ y^2=3n\) and \(z=x+y,\ z^{-1}=x-y\). The units of \(\mathbb Q[z,z^{-1}]\) are constant monomials. The unit \(xU+yV\) has product 1 with its image under \(z\mapsto z^{-1}\) and is odd under \(z\mapsto-z\). Thus \(U\), up to sign, is \(T_j(x)/x\) for a positive odd \(j\), where \(T_j\) is the Chebyshev polynomial of the first kind. In particular \(\deg H\) is even.

Since \(AB=3(1+2n)^2U^2V^2\), the class \(G\) would require \(C(-4/9)=0\). But at \(-4/9\), \(H=(9-U^2)/4,\ c=11/27\), giving \(U^2=207/11\), impossible over the rationals. In the remaining square class \(3C\) must be a square. For \(j\ge5\) take the positive zero \(x=\sin(\pi/j)\) of \(T_j\). Then \(-1/3<n=(x^2-1)/3<-1/8\). At this zero \(H=-1/n\) and \(C=-(3n+1)(8n+1)/n<0\). This eliminates every \(j\ge5\). The cases \(j=1,3\) yield \(2,Y\).

## Formulas using one individual square root

In the \(s\) coordinate one has \(n=(s^2-1)/6\) and the other radical satisfies \(t^2=(3s^2+5)/2\). In the \(t\) coordinate one has \(n=(t^2-4)/9\) and \(s^2=(2t^2-5)/3\). Each quadratic has conjugate irrational roots. An odd-degree polynomial input would yield an odd-degree product. Both its double cover and the one obtained by multiplying by the quadratic must have genus zero. Its unique finite odd root would have to be rational and also a root of the irreducible quadratic. This rules out every odd degree. Rational functions recurring integrally reduce to polynomials as before.

For a quadratic input in either coordinate, each of \(A,B\) has degree four. Its odd support is invariant under negation of the coordinate. To see this, lift the intersection values \(a=b,a=c,b=c\) and the relevant branch value through \(L=s^2\) or \(M=t^2\). In the \(s\) coordinate all possible odd roots of \(A\) are conjugate pairs from \(s^2=-2,-1,1/4,-5/3\); only the pair \(\pm1/2\) splits over the rationals. For \(B\) the values are \(-2,1,-5/4,-5/3\); only \(\pm1\) splits. In the \(t\) coordinate the respective lists are \(-1/2,1,23/8,5/2\) and \(-1/2,4,5/8,5/2\). Each list again has only one split pair. An even total number of odd roots forces the two elements of that split pair to occur together or both be absent.

A support of size four therefore makes the whole factor even. A support of size two leaves an even factor times the square of a linear polynomial. At the two opposite zeros of the corresponding coefficient \(a\) or \(b\), its value is 1. Those zeros are nonzero, and evaluating the linear square at them forces that square to be even. Thus a genuinely noneven input would require both \(A,B\) to have empty odd support. Their leading-coefficient ratio is 3. For the \(t\) coordinate both have rational normalization points, so their being squares up to constants makes this impossible. In the \(s\) coordinate \(A(\pm1)=1\), hence \(A\) is a rational square. The only possible class for \(B\) is then 3. But \(B(i)=1\), and \(1/3\) is not a square in \(\mathbb Q(i)\). Finally, an even quadratic function of either coordinate is affine in \(n\), already eliminated above.

~~~sh
node verify-three-mark-polynomials.mjs
~~~
