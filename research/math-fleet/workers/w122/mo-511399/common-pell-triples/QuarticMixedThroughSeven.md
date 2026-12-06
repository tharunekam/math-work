# All recurrent mixed rational inputs through degree seven

On the [quartic family](QuarticFourInputs.md), let \(B=t^2+2,\ C=B^4-4B^3+5B^2-3B+1\). If \(X(t)\in\mathbb Q(t)\) is positive integral and \((1+X)(1+BX)(1+CX)\) is square at infinitely many integers \(t\ge2\), then \(X\) is a polynomial of even degree. Through degree seven its only possibilities are precisely the four constructive inputs
\[
 B-1,\quad (t^2-t+1)^2-1,\quad (t^2+t+1)^2-1,\quad (t^3+t)^2-2 .
\]
All four work on every parameter. The even-degree conclusion has no upper bound on degree. The result concerns formulas recurring infinitely often across the family; additional inputs on an individual triple remain possible.

## Intersections and the two real cubic fields

Subtract the polynomial part of \(X\). The polynomial part has a bounded denominator at integers, whereas the proper fraction tends to zero, so infinite integrality forces the fraction to vanish. Set \(M=1+X,\ N=1+BX,\ W=1+CX\). An odd root means a finite geometric root of odd multiplicity. Siegel's theorem bounds the number of odd roots of \(MNW\) by two, since otherwise the square-root curve has positive genus and only finitely many integral specializations after clearing denominators.

Write \(D=B-1,\ T=t^3+t,\ J=T^2-1,\ Q=B^2-B+1,\ G=B^2-3B+1\). The shared intersections for \(M,N\), for \(M,W\), and for \(N,W\) lie respectively at
\[
 D=t^2+1,\qquad C-1=B(T-1)(T+1),\qquad C-B=QG .
\]
In \(\mathbb Q[t]\), \(Q=t^4+3t^2+3,\ G=t^4+t^2-1\) are irreducible. The first is Eisenstein at 3. The second has no rational root, is irreducible as a quadratic in \(t^2\), and a pair of non-even quadratic factors would have opposite linear coefficients and equal constant terms, impossible at constant coefficient \(-1\). The displayed other factors \(D,B,T-1,T+1\) are irreducible by the quadratic and rational-root tests. There is no triple intersection. We call an odd root unmatched in a factor if the other two factors have even multiplicity there, including multiplicity zero.

The factorization
\[
 C=D\,P_+P_-,\qquad P_\pm=t^3\pm t^2+2t\pm1
\]
has three distinct irreducibles. The real roots of the two cubics are \(w,-w\). In their isomorphic cubic fields \(B=w^2+2\) is a nonsquare. For example \(P_+(1)=5,\ P_+'(1)=7\), so Hensel gives a root congruent to 1 in \(\mathbb Q_5\). There \(B\equiv3\bmod5\).

If \(\deg X\) is odd, \(MNW\) has odd degree and exactly one odd root, necessarily rational. The polynomial \(N\) has odd degree and all its possible shared irreducibles have even degree. Thus the single unmatched root belongs to \(N\). All odd roots of \(W\) belong to shared intersections. Write \(W=\lambda SZ^2\), where the monic \(S\) is a product of some of \(B,T-1,T+1,Q,G\). Since \(W\) has odd degree, exactly one of \(T-1,T+1\) is selected. At \(w,-w\) one has \(W=1\), so \(S(w)S(-w)\) is a square in \(\mathbb Q(w)\). All the even factors contribute squares. The remaining factor contributes \(1-T(w)^2=1/B(w)\), since \(C-1=B(T^2-1)\). This contradicts the 5-adic calculation. Thus all odd degrees are excluded.

## Even degree when the last factor has no unmatched roots

Now \(S\) has even degree. The two cubic factors occur together or neither occurs, so \(S=B^bJ^jQ^cG^d\), with exponents zero or one. The scalar \(\lambda\) is positive. At \(t=i\), \(C=0,\ S(i)=\pm1\); a positive rational square class whose positive or negative is a square in \(\mathbb Q(i)\) is trivial. Absorb the rational square so that \(W=SZ^2\).

At \(w\), \(J=-1/B,\ G=-B/Q\). Positivity at this real place gives \(j=d\). Also \(B Q=(B^2-B)^2\) at either cubic factor of \(C\), as follows by reduction modulo \(B^3-3B^2+2B-1\). Thus \(B,Q\) have the same nontrivial square class there, and \(b+c+d\) is even. This leaves only
\[
 1,\quad BQ,\quad BJG,\quad JQG .
\]
For \(\deg X\le6\), \(\deg Z\le7<\deg C\). Therefore \(SZ^2\equiv1\bmod C\) determines \(Z\) by at most four choices up to overall sign. Each possible square root has opposite signs as its two choices in each of the three factor fields. At \(D\), \(S(i)=1\) in all four cases; choose \(Z=1\bmod D\). Write \(U=B^2-B\). Modulo either cubic the positive-list choices, before independent signs, are \(1,1/U,Q/U,1\), respectively. These are exact square inverses as direct reduction confirms.

The [checker](verify-quartic-mixed-inputs.mjs) solves the three congruences over the rationals. The degrees of \(X=(SZ^2-1)/C\) for the four sign choices are as follows; \(-1\) denotes zero.

| \(S\) | Degrees |
|---|---|
| \(1\) | \(-1,4,4,4\) |
| \(BQ\) | \(10,12,12,2\) |
| \(BJG\) | \(16,18,18,16\) |
| \(JQG\) | \(6,18,18,18\) |

Within the bound these are zero, the four known marks and \(4B(B-2)\). The last gives a squarefree part of degree ten in \(MNW\) and cannot recur.

## When the last factor takes the unmatched roots

The number of unmatched roots in \(N\) is even because its possible shared factors have even degree. For even \(\deg X\), the numbers in \(M,W\) have the same parity. If \(W\) has one unmatched root, \(M\) has one and \(N\) has none. If \(W\) has two, \(N\) again has none. We thus treat \(N\) with no unmatched root, allowing for either possibility.

Write
\[
 N=\kappa D^i Q^aG^b V^2,\qquad i,a,b\in\{0,1\}.
\]
At a root of \(B\) the factors \(D,Q,G\) have values \(-1,1,1\), and \(N=1\). Since \(\kappa>0\), we may take \(\kappa=1,\ V\equiv1\bmod B\) for \(i=0\), or \(\kappa=2,\ V\equiv t/2\bmod B\) for \(i=1\), after changing an overall sign. This uses precisely the two rational square classes whose positive or negative is square in \(\mathbb Q(\sqrt{-2})\).

**Degrees zero and two.** A fixed positive rational constant cannot recur by [the original construction](QuarticFourInputs.md). An even quadratic is linear in \(B\), hence already classified in [the even-polynomial calculation](QuarticPolynomialAndPellInputs.md). For a non-even quadratic with \(N\) as displayed, \(\deg N=4\). If \(i=0\), \(N\) is either one even quartic times a constant or a square of \(1+kB\); both force \(X\) even. If \(i=1\), \(a=b=0\), and the linear \(V\) equals \(t/2\), again forcing an even \(X\).

**Degree four.** Even \(X\) is quadratic in \(B\) and already classified. For mixed \(X\), \(\deg N=6\). If \(i=0\), a single quartic would leave a linear \(V\equiv1\bmod B\), impossible. Otherwise \(N=V^2,\ V=1+B(lt+k),\ l\ne0\). At a root of \(B\), \(M=1+2(lt+k)\) is nonzero. At the real root of either \(T\pm1\), \(M=0\) would give \(N=1-B<0\). Consequently \(M\) has no odd root paired with \(W\), and \(N\) has no odd roots at all. It follows that \(M\) has at most two odd roots. If it has two, none can occur in \(W\), so \(W\) has no unmatched root and the preceding table applies. Otherwise \(M\) is a square up to scalar, and its leading coefficient \(l^2\) makes it a square. The polynomial Pell classification in the preceding paper gives only \(X_\pm\) at this degree.

If \(i=1\), a quartic with \(D\) would leave constant \(V\equiv t/2\bmod B\), impossible. Thus \(V=t/2+kB\) and
\[
 M=D(1/2+2kt+2Bk^2).
\]
For \(k\ne0\) the final quadratic is irreducible with discriminant \(-32k^4\), is non-even, and has no shared intersection. Its two odd roots use the entire allowance. Again \(W\) has no unmatched roots and the table applies.

**Degree six.** If \(W\) has one unmatched root, \(M\) has one, so its shared odd support has odd degree and includes exactly one of \(T\pm1\). In this case \(W\) also contains that same cubic with odd multiplicity. This case is treated separately below. For now suppose \(W\) has two unmatched roots, so \(M,N\) have none. The odd support of \(M\) then consists of powers of \(D,B,J\), since even degree forces the two cubics together. The exponent of \(D\) is exactly \(i\), because \(W=1\) when \(D=0\).

For \(i=0,\ a=b=0\), \(N=V^2\). The real-root sign argument excludes \(J\) from \(M\). Hence \(M\) is a square or \(B\) times a square; the leading coefficient is itself square. In the former case the polynomial Pell classification gives degrees \(4|n|\), excluding six. In the latter, writing \(M=B U^2\) gives \((BU-V)(BU+V)=B-1\), impossible with \(\deg V=4\).

For \(i=0,\ a+b=2\), \(V=1\); this gives the regular input. For \(i=0,\ a+b=1\), \(N=(B^2-eB+1)(1+kB)^2\), \(e=1\) or \(3\). Thus \(X\) is even. If \(J\) divides \(M\), then \(M=\lambda J\). At a root of \(B^2-eB+1\), \(C=B\) and the regular input \(J-1\) takes value \(-1/B\), whence \(N=(\lambda-1)(B-1)\); therefore \(\lambda=1\). Otherwise \(M\) is a square or \(B\) times a square in \(t\). Since it is even and cubic in \(B\), it must be \((B-2)(u+vB)^2\) or \(B(u+vB)^2\) after absorbing its square leading coefficient. In the latter case \(M(0)=0\) in the \(B\) variable forces \(k=(e-1)/2\); the only nonzero case gives \(M=B(B^2-B-4)\). In the former \(M(2)=0\) forces \(e=3,k=-1\), giving \(M=(B-1)(B-2)^2\). Neither has the required square factor.

For \(i=1,\ a+b=1\) the linear \(V\) is \(t/2\); the two possible \(N=t^2D Q/2,t^2D G/2\) both give \(MNW\) with squarefree part of degree fourteen. For \(i=1,\ a=b=0\), \(V=t/2+BK\) with \(K=lt+k,\ l\ne0\), and \(M=D L,\ L=1/2+2tK+2B K^2\). Its remaining odd support can only be \(B\), since \(\deg L=4<6=\deg J\). If \(B\mid L\), evaluation at its roots forces \(K=t/8\), giving \(L=B(B+6)/32\), whose cofactor is not square up to scalar. Otherwise \(2L\) is square by its leading coefficient. Writing \(2L=Y^2\) gives
\[
 (Y-1-2tK)(Y+1+2tK)=8K^2 .
\]
After choosing the sign of \(Y\), the second factor has degree two, making the first a nonzero constant \(d\). Evaluation at the root of \(K\) gives \(d=-2\), whence \(K=-t\). The resulting product again has squarefree part of degree fourteen by the checker. Both quartics with \(i=1\) exceed degree eight.

**The case of one unmatched root in each of \(M,W\) at degree six.** An even \(X(t)\) cannot have this pattern. The unmatched roots of each individual even factor occur in pairs interchanged by \(t\mapsto-t\), and zero has even multiplicity. For a non-even \(X\) the list of \(N\) above leaves only \(a=b=0\): a selected quartic forces \(V=1+kB\), \(1\), or \(t/2\), all giving even \(X\). With \(a=b=0\), \(N\) is either \(V^2\) or \(2(t^2+1)V^2\), nonnegative on the entire real axis. But \(M\) must contain one of \(T\pm1\) with odd multiplicity, and at its real root \(N=1-B<0\). This disposes of the last case.

The checker uses fraction-free Gaussian elimination for the sixteen Chinese-remainder lifts, exact polynomial division for every resulting input, and characteristic-zero polynomial gcds for all squarefree parts. The source is self-contained.

~~~sh
node verify-quartic-mixed-inputs.mjs
~~~
