# Even pole orders on all the higher Pell conics

Use the normalized coefficients, parameter and input of [the higher three-mark pencils](HigherUniformBranch.md). Thus \(r>1\), \(p=(r+1)/(r-1)\), \(o=2/(r-1)\), \(B=pA+o,\ C=A+B+r^2AB\). Write \(\beta=(r+1)^2/(4r)\), \(\gamma=2r^2/(r+1)\). Consider any populated Pell subsequence with fixed positive rational square class \(c\) and infinitely many integral models, parametrized by
\[
 S^2=c(1+\beta A),\qquad T^2=c(1+\gamma\beta A).
\]
All coordinates have bounded denominators on the integral specializations under consideration. The two points at infinity on this conic are conjugate: if \(\gamma\) were a rational square then \((T-\sqrt\gamma S)(T+\sqrt\gamma S)=c(1-\gamma)\ne0\), which gives only finitely many values with bounded denominators.

Every rational function \(H\) on this conic that gives a positive integral input (up to the fixed scaling of the pencil) and a square product \((1+AH)(1+BH)(1+CH)\) infinitely often is regular on the affine conic, with even common pole order at infinity. This applies to every degree and every such square-class twist.

The regularity follows from Siegel's theorem as in [the full original conic calculation](FullConicInputs.md). Any affine pole gives a third missing point for integral triples \((S,T,H)\). Write \(d>0\) for the common pole order. The pole order of the product at either endpoint is \(8+3d\). For odd \(d\) the double cover ramifies at both endpoints. Any further branch point would give positive genus by Riemann–Hurwitz and contradict Siegel for the integral square-root specializations. Thus every zero of odd multiplicity of \(1+AH\) at finite \(A\) would also have to be a zero of \(1+BH\) or \(1+CH\).

Choose either real endpoint at infinity. On the two rays approaching it one can take \(A\) from zero to infinity, with opposite sign pairs \((S,T)\) related by simultaneous negation. A local real parameter at the endpoint changes sign between the rays. An odd-order pole of \(H\) therefore tends to minus infinity on one ray. There \(1+AH=1\) at \(A=0\) and tends to minus infinity. It has a zero of odd multiplicity at some \(A>0\), where \(A,B,C\) are distinct and positive. Thus neither other factor vanishes. This excludes odd \(d\). For even \(d\) an independent geometric double cover would have four points at infinity, also impossible by Siegel. Hence the product is a square up to a constant, and the existence of positive rational square specializations makes that constant a rational square. The thirteen normalized conics in the preceding paper consequently also exclude nonconstant order-one formulas whenever there are infinitely many integral models on the stated normalization.

## The first higher non-normalized example

For the pencil at \(r=9\) containing \((27,34,74419)\), take \(c=9/76\). The displayed model gives \(A=27,\ S=3,\ T=12\); \(\beta=25/9,\ \gamma=81/5\). Through order two, the only recurring positive inputs on this twist are \(1,5,81\). In particular this classifies every rational mixed formula of that order, including polynomials of total degree at most two in the two Pell radicals. This is an infinite-family statement, with a separate finite specialization question beyond these formulas.

Put \(U_A=1+AH\). Its odd zeros can occur only above \(A=-1,-1/5,-1/81\), obtained by setting \(A=B\) or \(A=C\). Each of these fibers is an irreducible quartic over \(\mathbb Q\). At each value neither \(S^2,T^2\) nor their ratio is a rational square. Thus the odd support of \(U_A\) is a union of whole fibers. Each selected fiber contributes four zeros and \(\deg(U_A)_\infty\le8\), so at most two can occur.

Writing the corresponding factors \(1+dA\), with \(d\in\{1,5,81\}\), gives
\[
 1+AH=\lambda\prod(1+dA)\,U^2 .
\]
Indeed the remaining divisor is even including at infinity, and this is a rational conic with a rational point. The function \(U\) has common pole order at most \(2-j\) for \(j\) selected fibers and is regular elsewhere. At \(A=0\) the four points have coordinates \((\pm\sqrt c,\pm\sqrt c)\), so after a rational rescaling \(\lambda=1\) or \(c\).

For \(j=2\), \(U\) is constant. For \(j=1\) it has the form \(u+vS+wT\). Its square is constant across those four points, so \(uv=uw=vw=0\). Consequently the nonempty cases yield only \(H=d\), or \(H=d+h+dhA\) with \(h\) a different selected factor or either of \(\beta,\beta\gamma\). These are twelve distinct tests, including the three positive fixed inputs.

For \(j=0\), a function \(U\) of pole order at most two lies in the span of \(1,S,T,ST,A\). At the four \(A=0\) points, its values are signs when \(\lambda=1\), and rational multiples of \(\sqrt c\) when \(\lambda=c\). Equating coefficients at the four points leaves, up to signs and an arbitrary multiple of \(A\), only the functions \(1,ST/c\) with \(\lambda=1\), or \(S/c,T/c\) with \(\lambda=c\). This gives four one-parameter expressions:
\[
 2k+k^2A,\quad
 \beta(1+\gamma)+\beta^2\gamma A+2kST/c+k^2 A,\quad
 \beta+2kS+ck^2A,\quad
 \beta\gamma+2kT+ck^2A .
\]
Since the first factor is already square up to scalar, the product of the second and third must be square up to scalar.

The [exact verifier](verify-r9-mixed-quadratics.mjs) parameterizes the conic by the line through \((3,12)\) of slope \(z\). It clears the square denominator of the two-factor product and expands its square root from the leading coefficient as in the preceding conic proof. It tests degree drops separately, then takes exact necessary polynomial gcds in \(k\). After removing factors from the leading coefficient, their degrees are \(2,0,0,0\). The first yields only \(k=0\). All twelve remaining nonempty-support candidates are checked by squaring polynomial coefficients over the rationals. Exactly the three stated constants pass. The zero input in the empty-support calculation is discarded by positivity.

~~~sh
node verify-r9-mixed-quadratics.mjs
~~~
