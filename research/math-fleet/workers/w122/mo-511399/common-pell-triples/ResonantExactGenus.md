# The exact fixed-input genus for every odd height

Fix an odd \(h\ge3\), let \(H=h^2,\ B=(H-1)/2\), and retain the resonant cubic and its notation from ResonantFixedInputs.md. For every positive rational input \(m\ne H\), the curve \(y^2=F_T(m)\) has genus \(h+1\), with precisely two exceptions:
\[
                   m=-1/E(0),\qquad m=-1/C(0).
\]
At each of these two values the genus is \(h\). Here \(E(0),C(0)\) mean the values at \(T=0\). The exceptions are positive distinct nonintegers. In particular the genus is exactly \(h+1\) for every positive integer \(m\ne H\), in every odd height. The earlier qualitative Faltings conclusion for all positive rational inputs follows as before.

It suffices to eliminate a negative rational collision \(C(n)=E(n)=-1/m\) apart from \(m=H\). Write \(k=(h-1)/2\) and \(n=1+2HE\). The preceding paper gives
\[
 2H(C-E)=(n+1)(R(n)^2-1),\quad
 R(n)=\frac{(B-h)U_k(n)-(B+h)U_{k-1}(n)}{B}.
\]
The value \(n=-1\) gives \(m=H\). If \(n<-1\), the bound \(|R(n)|\ge h-h/B>1\) excludes the other factor. A negative \(E\) requires \(n<1\). The remaining candidate is rational \(-1<n<1\).

Set \(x=2n=a/v\) in lowest terms with \(v>0\). The polynomial \(U_j(x/2)\) is monic integral of degree \(j\), by its recurrence with initial values \(1,x\). The rational-root theorem applied to \(R=\epsilon\), \(\epsilon=\pm1\), yields \(v\mid B-h\). In particular \(v\) is odd. If \(v=1\), then \(x=-1,0,1\), and the recurrence gives \(u=U_k(x/2),w=U_{k-1}(x/2)\in\{-1,0,1\}\). The equation is \(B(u-w-\epsilon)=h(u+w)\). Since \(\gcd(B,h)=1\) and \(B\ge4\), this forces \(u+w=0\) and hence \(2u=\epsilon\), impossible.

For \(v\ge3\), let \(\alpha+\alpha^{-1}=x\). Its primitive irreducible polynomial is \(vX^2-aX+v\), and both complex conjugates have absolute value one. Its absolute logarithmic Weil height is therefore \(\mathrm h(\alpha)=\tfrac12\log v\). Using \(U_j(n)=(\alpha^{j+1}-\alpha^{-j-1})/(\alpha-\alpha^{-1})\) and multiplying by \(B(\alpha-\alpha^{-1})\alpha^{k+1}\), the equation \(R=\epsilon\) becomes a quadratic in \(Y=\alpha^k\):
\[
 A_0Y^2+A_1Y+A_2=0,\qquad
 A_0=\alpha\big((B-h)\alpha-(B+h)\big),\quad
 A_1=-\epsilon B(\alpha^2-1),\quad
 A_2=(B+h)\alpha-(B-h).
\]
The leading coefficient is nonzero since \(|\alpha|=1\) and \(B+h>B-h>0\). At finite places the maximum of the three coefficients is at most \(\max(1,|\alpha|)^2\), and at each archimedean place it is at most \(2B\). Hence
\[
 \mathrm h(A_0:A_1:A_2)\le 2\mathrm h(\alpha)+\log(2B).
\]
The elementary quadratic root bound gives \(\mathrm h(Y)\le \mathrm h(A_0:A_1:A_2)+\log2\): locally use the maximum coefficient divided by \(|A_0|\), with a factor of two at archimedean places, and sum by the product formula. As \(\mathrm h(\alpha^k)=k\mathrm h(\alpha)\), we deduce
\[
                        v^{(h-5)/4}\le4B=2(h^2-1).
\]
At \(h=33\), \(3^7=2187>2176\). For every subsequent odd height the left lower bound grows by \(\sqrt3\) and the right upper bound by \(((h+2)^2-1)/(h^2-1)=(h+3)/(h-1)<\sqrt3\). This eliminates all \(h\ge33\).

For \(3\le h\le31\), the companion 858-character integer verifier tests every \(v\mid B-h,\ |a|<2v,\ \gcd(a,v)=1\), and both signs. Writing \(D_j=v^jU_j(a/(2v))\), one has \(D_0=1,D_1=a,D_{j+1}=aD_j-v^2D_{j-1}\). The test is \((B-h)D_k-(B+h)vD_{k-1}=\pm Bv^k\). The complete enumeration checks 9,845 reduced fractions and finds no solution. This finishes the rational collision exclusion.

The \(h\) roots of \(C+1/m\) and the two linear roots of \(A+1/m,E+1/m\) are consequently distinct for each positive rational \(m\ne H\), by the negative critical value and \(A\)-collision proofs of the preceding paper. The parameter \(n\) is affine in \(T^2\). Its only possible finite branch loss is the image of \(T=0\). At that point \(-1/A=H\), \(3<-1/E<4\), and \(0<-1/C<1\). This proves the stated two exceptions and all genus values by the hyperelliptic branch count. The original square at \(m=H\) is supplied by the signed Pell identity.

W100 derived this rational-trace exclusion and the exact genus formula for W122's resonant Pell construction. The older all-height genus lower bound and rational finiteness proof remain valid independently.


## An effective bound for square integral inputs

If \(m\ne H\) is a positive integer square and \(T\) is an integer, the descent to a nonsquare polynomial gives a computable bound as well. Set \(d=h+2,\ n_0=Hn=2B^2T^2-(H^2+1)/2\), and take the integer polynomial
\[
 Z=H^k\big((B-h)U_k(n)-(B+h)U_{k-1}(n)\big).
\]
Integrality follows from the recurrence for \(H^jU_j(n)\). The square-cleared polynomial is
\[
 P(T)=[H+m(T^2-1)] [H^2+m(B^2T^2-(B+1)^2)]
       [(H-m)H^h+m(T^2-1)Z^2].
\]
Indeed (1) in ResonantFixedInputs.md gives \(1+HC=(T^2-1)Z^2/H^h\), so \(P=H^{h+4} F_T(m)\). This has degree \(2d\) and leading coefficient \(a^2\) with \(a=m^{3/2}B\,\mathrm{lc}(Z)>0\). It is nonsquare by the genus theorem. If \(F_T(m)\) is a rational square, the integer \(P(T)\) is an integer square. Write \(L=\max(2,\|P\|_1)\), the sum of the absolute coefficients if greater than two. Then
\[
                         |T|\le (2L)^{6d+6}.
\]

To see this, take the polynomial part \(Q\) of the Laurent expansion of \(\sqrt P\) at positive infinity. If the coefficients starting at degree \(d\) are \(q_j\), the square-root recursion gives denominator dividing \((2a)^{2j-1}\) for \(j\ge1\). In particular \(M=(2a)^{2d-1}\) clears \(Q\). On \(|z|=1/(2L)\), the power series \(\sqrt{z^{2d}P(1/z)}\) with constant term \(a\) is analytic and has absolute value at most \(2a\), since the nonconstant part of its radicand is at most \(1/2\). Thus \(|q_j|\le2a(2L)^j\) and \(\|Q\|_1\le(2L)^{d+2}\). At \(T\ge4L\), the tail in \(\sqrt{P(T)}-Q(T)\) has absolute value at most \(4a(2L)^{d+1}/T\). If \(T>(2L)^{6d+6}\), this is less than \(1/M\), forcing equality with \(Q(T)\) whenever \(P(T)\) is an integer square. But the nonzero integer polynomial \(M^2(P-Q^2)\) has every root of absolute value at most \(1+M^2(L+\|Q\|_1^2)\le(2L)^{6d+6}\). This contradiction gives the bound. The same conclusion applies at negative integers by evenness of \(P\).
