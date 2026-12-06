# The four recurrent rational inputs are exhaustive

Set \(B=t^2+2\) and \(C=B^4-4B^3+5B^2-3B+1\). If \(X\in\mathbb Q(t)\) is positive integral and \((1+X)(1+BX)(1+CX)\) is an integer square for infinitely many integers \(t\ge2\), then \(X\) is one of
\[
 B-1,\qquad(t^2-t+1)^2-1,\qquad(t^2+t+1)^2-1,\qquad(t^3+t)^2-2 .
\]
Each works for every \(t\ge2\), as shown in [the constructive identities](QuarticFourInputs.md). A fifth or sixth input on an individual triple, or a formula after a change of parameter, remains possible.

The [uniform degree bound](QuarticUniformDegreeBound.md) shows that \(X\) is a polynomial of even degree at most 76. The [classification through degree nine](QuarticMixedThroughNine.md) leaves the 34 even degrees \(10\le d\le76\). Put \(M=1+X,\ N=1+BX,\ W=1+CX\). At most two geometric roots have odd multiplicity in \(MNW\). The possible intersections and irreducibilities are proved in the [factor analysis](QuarticMixedThroughSeven.md). In what follows, an unmatched root has odd multiplicity in exactly one factor. There is no triple intersection.

## The case of a single unmatched root in W

A unique unmatched root of \(W\) is rational, say \(b\). Its other odd irreducible factors can only be \(B,T-1,T+1,Q,G\), where \(T=t^3+t,\ J=T^2-1,\ Q=B^2-B+1,\ G=B^2-3B+1\). Since \(W\) has even degree, exactly one of the two cubics occurs. We have
\[
 W=\lambda(t-b)(T+\epsilon)E(t)Z(t)^2,\qquad \epsilon=\pm1 ,
\]
with \(E(t)\) a product of the even polynomials \(B,Q,G\).

Write \(D=B-1\) and \(P_{\pm}(t)=t^3\pm t^2+2t\pm1\). Then \(C=DP_+P_-\). Let \(w\) be the real root of \(P_+\). Both \(w\) and \(-w\) are zeros of \(C\), and \(W(w)=W(-w)=1\). Multiplying the two values and discarding squares in the cubic field \(K=\mathbb Q(w)\) gives
\[
 (b^2-w^2)(1-T(w)^2)=(b^2-w^2)/B(w)\in K^{\times2},
\]
using \(C=1+BJ\). The element \(B(w)\) has norm 1, since it generates \(K\) and satisfies \(z^3-3z^2+2z-1=0\). The norm of \(b^2-w^2\) is \(P_+(b)P_-(b)=b^6+3b^4+2b^2-1\). Consequently \(x=b^2+1\) gives an affine rational point on \(y^2=x^3-x-1\). This curve has rank zero and trivial rational torsion. Its rational group consists only of the point at infinity. This eliminates the single unmatched root in \(W\) at every even degree. [LMFDB 368.g1](https://www.lmfdb.org/EllipticCurve/Q/368/g/1) · [Cremona 368f1, underlying table](https://github.com/JohnCremona/ecdata/blob/master/allcurves/allcurves.00000-09999#L1529)

## Two factors with all their odd roots matched

All shared irreducibles of \(N\) have even degree, so \(N\) has an even number of unmatched roots. Once the preceding case is removed, at least two of \(M,N,W\) have none. For any such factor its monic squarefree part belongs to the corresponding list below. Each letter used as an exponent is zero or one.

| Factor | Monic squarefree part | Scalar multiplying a rational square |
| --- | --- | --- |
| \(M\) | \(M_s=D^i B^j J^h\) | determined by the other factor |
| \(N\) | \(N_s=D^{i'}Q^a G^b\) | \(\kappa=1\) for \(i'=0\), \(\kappa=2\) for \(i'=1\) |
| \(W\) | \(W_s\in\{1,BQ,BJG,JQG\}\) | 1 |

These are the residue-field restrictions in the factor analysis above. The leading coefficients of \(M,N,W\) agree. Thus the scalar for either member of the pair is a common square class. For \(M,N\), the exponents \(i,i'\) agree since \(W=1\) at \(D=0\). For \(N,W\) one must have \(i'=0\).

Naming the polynomial roots of the first and second factors \(U,V\), respectively, gives a norm \(aV^2-bU^2=r\) from each row.

| Pair | \(a\) | \(b\) | \(r\) | Number | \(\deg(bU^2)\) |
| --- | --- | --- | --- | ---: | --- |
| \(M,N\) | \(N_s\) | \(BM_s\) | \((1-B)/\kappa\) | 32 | \(d+2\) |
| \(M,W\) | \(W_s\) | \(CM_s\) | \(1-C\) | 32 | \(d+8\) |
| \(N,W\) | \(BW_s\) | \(CN_s\) | \(B-C\) | 16 | \(d+10\) |

Two \(M,N\) rows split over the rationals. They have \(M_s=D^i B,\ N_s=D^i\), and give \((V-BU)(V+BU)=-D^{1-i}/\kappa\). At least one factor has degree \(\deg V=(d+2-2i)/2\), greater than the degree \(2-2i\) of the right side throughout the range in question. Both are therefore excluded.

## Reduction to a finite linear calculation

The verifier works in \(\mathbb F_p[t]\), separately for each of \(p=251,257,263\). On each remaining row it divides \(a,b,r\) by the monic common divisor of \(a,b\) after reduction, rejecting a row if this does not divide \(r\). It checks that the reduced \(ab\) has at least one odd root. This ensures that \(b/a\) is a nonsquare over \(\mathbb F_p(t)\).

**Rational denominators and a possible drop in degree.** For any rational solution before reduction, scale \(U,V\) by the same rational number \(s\) to give \(p\)-integral coefficients with a nonzero reduction of at least one coordinate. The resulting norm is \(s^2r\). The original \(r\) is \(p\)-integral and primitive, so \(s\) is \(p\)-integral. If \(p\) divides \(s\), the reduced nonzero pair solves the homogeneous norm, contradicting the nonsquare ratio. Thus \(s\) is a unit. In particular the original \(U,V,X\) are \(p\)-integral. The linear calculation uses the degrees in characteristic zero as upper bounds on the reduced coordinates. It keeps every nonzero vector in the kernel even if its leading coefficient vanishes. The final checks verify the actual coordinate degrees on each surviving line.

Let \(m=\deg U,\ n=\deg V,\ \delta=n-m=(\deg b-\deg a)/2\). Switch the sign of \(V\) if necessary to match leading coefficients over the rationals. Let \(\gamma=\sqrt{b/a}=t^\delta\sum_{j\ge0}s_jt^{-j}\) with \(s_0=1\). Its expansion at infinity commutes with reduction because \(a,b\) are monic and \(p\) is odd. Cancellation of a common factor preserves this expansion. Since \((V-\gamma U)(V+\gamma U)=r/a\), \(V-\gamma U\) has degree at infinity \(\deg r-\deg a-n\) when \(a,b,r\) have been divided by a common factor. Equivalently one can use the original triple before dividing. All residual right sides used by the checker have the same degree difference \(\deg r-\deg a\) before and after reduction. For the high degrees tested, the expansion uniquely determines \(V\) as the polynomial part of \(\gamma U\) and requires the coefficients of \(t^{-1},\dots,t^{-h}\) in \(\gamma U\) to vanish, where \(h=\deg a+n-\deg r-1\ge0\). These are homogeneous linear conditions on the \(m+1\) coefficients of \(U\). They continue to hold after coefficientwise reduction, including when a leading coefficient becomes zero.

The residual right side is squarefree up to scalar, and the checker factors it into irreducibles over \(\mathbb F_p\). At each factor \(f\), if \(a=0\bmod f\) one must have \(U=0\bmod f\). If \(b=0\bmod f\), one must have \(V=0\bmod f\). Otherwise \(U,V\) cannot both vanish modulo \(f\), since \(f^2\) would divide the norm. The relation is therefore \(V=\pm\sqrt{b/a}\,U\bmod f\). A nonsquare ratio at this place excludes the row. Every sign choice gives further linear conditions in the finite residue fields.

Each resulting vector space has dimension at most one in this computation. For a nonzero line we compute the actual norm of a generator, verify proportionality to \(r\), and test that scaling to \(r\) uses a square multiplier. We reconstruct \(X\) from the first factor and count geometric roots of odd multiplicity of \(MNW\) by exact polynomial gcds. This count cannot exceed two after reduction of a rational solution. To see this, write \(MNW=cHY^2\) over \(\mathbb Q_p\) with \(\deg H\le2\), scale \(H,Y\) to primitive integral polynomials and apply Gauss's lemma. Whenever the reduction is nonzero it is a square times a polynomial of degree at most two up to scalar. The primes here exceed the maximum product degree, \(3\cdot76+10=238\).

| Prime | Rows excluded by local nonsquares | Degree cases after row tests | Projective lines tested | Scaling or integral-polynomial failures | More than two odd roots | Survivors |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 251 | 9 | 2,346 | 135 | 0 | 135 | 0 |
| 257 | 8 | 2,380 | 203 | 0 | 203 | 0 |
| 263 | 4 | 2,516 | 136 | 51 | 85 | 0 |

Each prime suffices on its own. As a positive control the same routine at \(p=251\) recovers all four known nonzero heights in the lower degrees where its Laurent bound applies. The earlier low-degree proof covers all cases where that bound would be negative. Together the elliptic obstruction, the finite calculations and the degree bound give the stated exhaustive result.

Run the [standalone verifier](verify-quartic-all-degrees.mjs) with Node and compare its JSON output with the [recorded receipt](quartic-all-degrees.json).

~~~sh
node verify-quartic-all-degrees.mjs
~~~
