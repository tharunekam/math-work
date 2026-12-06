# All recurrent rational inputs through degree nine

The four inputs of [the positive quartic family](QuarticFourInputs.md) exhaust every \(X\in\mathbb Q(t)\) of degree at most nine which is positive integral and gives a square product for infinitely many integers \(t\ge2\). We use the [odd-degree theorem and classifications through degree seven](QuarticMixedThroughSeven.md) and the [degree-eight result when the third factor has no unmatched root](QuarticLiftSpecializations.md). Below \(X\) has degree eight and the third factor \(W=1+CX\) has at least one unmatched odd root.

Keep \(B=t^2+2,\ D=B-1,\ T=t^3+t,\ J=T^2-1,\ Q=B^2-B+1,\ G=B^2-3B+1\), with \(M=1+X,\ N=1+BX\). There are exactly two unmatched roots overall in this case. The number belonging to \(N\) is even, and at least one belongs to \(W\); thus \(N\) has none. The shared-intersection and \(B=0\) calculation gives
\[
 N=\kappa D^iQ^aG^b V^2 .
\]
For \(i=0\) take \(\kappa=1,\ V\equiv1\bmod B\); for \(i=1\) take \(\kappa=2,\ V\equiv t/2\bmod B\). Selecting both quartics when \(\deg N=10\) would leave respectively a linear \(V\equiv1\) or a constant \(V\equiv t/2\), impossible. If \(M\) has one unmatched root, it is rational and the matched odd support must include one of the cubics \(T\pm1\) by parity. At a real root of this cubic \(N\) must equal \(1-B<0\). In particular this case is impossible whenever \(N\) is nonnegative on the real line.

When both unmatched roots belong to \(W\), the allowed odd factors of \(M\) are \(D^i B^j J^h\) with \(j,h\in\{0,1\}\). The exponent of \(D\) is exactly \(i\); the two cubics in \(J\) occur together by parity. If \(N\) is nonnegative on the real line they cannot occur. The scalar in \(M\) is a rational square times \(\kappa\) by comparison of the leading coefficients.

## Neither quartic selected

If \(N=V^2\), \(M\) is either a square or \(B\) times a square. Writing \(M=BU^2\) would give \((BU-V)(BU+V)=B-1\), impossible for \(\deg V=5\). If both factors are square, the [polynomial Pell classification and all-parameter check](QuarticPolynomialAndPellInputs.md) identify indices \(\pm2\) at degree eight and exclude both at every \(t\ge2\).

For \(N=2D V^2\), put \(V=t/2+BK\) with \(K\) quadratic. Then \(M=D L\), with
\[
 2L=1+4tK+4BK^2=(1+2tK)^2+8K^2.
\]
If \(2L=Y^2\), choose the sign of \(Y\) so that \(Y+1+2tK\) has degree three. The product \((Y-1-2tK)(Y+1+2tK)=8K^2\) has degree four, so the first factor is linear. At its root \(K\) vanishes and the other factor is 2, contradicting the even multiplicity on the right. If \(2L=BY^2\), reduction of \(1+4tK\) modulo \(B\) forces \(K=t/8+uB,\ u\ne0\). Hence \((Y-2K)(Y+2K)=4ut+1/2\), impossible because one factor has degree two and the right-hand side is nonzero of degree one.

## A selected quartic and two unmatched roots in \(W\)

For \(i=0\), write \(N=Q_e(1+Bv)^2\), \(Q_e=B^2-eB+1,\ e=1,3,\ v=lt+k\), with \(l\ne0\). If \(e=1\) then \(N\ge0\) and \(M=B^jU^2\). At \(Q=0\) one has \(M=1-1/B=B\). In the quartic residue field \(B\) is a nonsquare: \(t=1\) is a simple root of \(Q\bmod7\), with \(B\equiv3\bmod7\). This excludes \(j=0\). For \(j=1\), at the two roots of \(B\), \(M=1-e+2v\) cannot vanish at both because \(l\ne0\).

For \(e=3\), \(M=B^jJ^h U^2\). At \(G=0\), \(M=J=t^2,\ B=D^2,\ D=t^{-2}\). If \(h=1,j=0\), \(U\) is linear but \(U^2=1\bmod G\), so \(U\) would be constant. If both exponents are one, \(U\) is constant and \(B U^2=1\bmod G\), impossible. With \(h=0\), \(j=1\) is excluded at \(B=0\) as above. With \(h=j=0\), \(U^2=t^2\bmod G\), and degree four implies after a sign choice \(U=t+cG\). Comparing \(M=U^2=B-2+2Gv+BGv^2\) gives
\[
 2ct+c^2G=2(lt+k)+B(lt+k)^2.
\]
The degree-three term forces \(k=0\), the linear term forces \(c=l\), and the quadratic coefficient then gives \(c^2=2l^2\), impossible.

For \(i=1\), write \(N=2D Q_e(t/2+kB)^2\), and \(M=2D B^j J^h U^2\). At \(Q=0\), \(M=B,\ D=B^2\). The real sign condition has already excluded \(J\) for \(e=1\). This would require \(2B\) to be square if \(j=0\) or \(2\) if \(j=1\). They are excluded respectively at \(t=1\bmod7\) and \(t=5\bmod19\), simple roots of \(Q\). At \(G=0\), \(M,J,B,D\) are squares by the preceding identities. But \(2\) is a nonsquare in that field, as witnessed by the simple root \(t=5\bmod11\). This excludes \(e=3\).

## One unmatched root in each of \(M,W\)

Only \(e=3\) remains, by real nonnegativity in all other cases. At a root of \(T+\epsilon,\ \epsilon=\pm1\) dividing \(M\), \(N=-D,\ QG=-D\), hence \(G=-D/Q\).

For \(i=1\), the condition gives \((t/2+kB)^2=Q/(2D)\). This is impossible in either cubic field: at the simple roots \(t=2\bmod11\) for \(\epsilon=1\) and \(t=9\bmod11\) for \(\epsilon=-1\), the square class \(2DQ\) is the nonsquare \(2\bmod11\).

For \(i=0\) one needs \((1+B(lt+k))^2=Q\) in that field. One has \(Q=(D-\epsilon t)^2\bmod(T+\epsilon)\). Reducing and comparing coefficients yields
\[
 k t^2+l t+1+2k-l\epsilon=\sigma(t^2-\epsilon t+1),\qquad \sigma=\pm1 .
\]
Thus \(k=\sigma,\ l=-\epsilon\sigma,\ 1+3\sigma=\sigma\), impossible. This exhausts the degree-eight cases. All odd degrees, including nine, are excluded by the cubic-field argument in the preceding paper.

The [small checker](verify-quartic-eighth-identities.mjs) verifies the residue identities and the simple-root nonsquare certificates over 7, 11 and 19. The simple roots give embeddings in the corresponding \(p\)-adic fields by Hensel's lemma, so rational denominators do not weaken the local obstructions.

~~~sh
node verify-quartic-eighth-identities.mjs
~~~
