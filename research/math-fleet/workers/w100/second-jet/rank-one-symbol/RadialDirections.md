# Straight radial geodesics for the fourth midpoint equation

Let \(C\) be a \(C^1\) field of symmetric real cubics on an open subset of a finite-dimensional Euclidean space. We identify a cubic with its vector-valued symmetric bilinear product using the Euclidean metric. Suppose \(C\) satisfies JD Jones's fourth midpoint equation
\[
 Q_C(J)(v)=2C(v,J_v(v,v))+5J_{C(v,v)}(v,v)-4J_v(v,C(v,v))=0,\qquad J_w=DC[w].
\]

**Radial zero theorem.** Fix any point \(a\) in the ambient space. If \(C(x)(x-a,x-a)=0\) throughout the open set, then \(C=0\) there. The assertion holds in all dimensions. There is no homogeneity assumption, and \(a\) may be outside the domain.

**Straight radial geodesics.** Suppose the dimension is at least two and the domain is star-shaped about a point \(a\) in it. If every radial segment through \(a\) is an unparameterized geodesic for the connection with coefficients \(C\), then \(C=0\). Equivalently the hypothesis is that \(C(x)(x-a,x-a)\) is parallel to \(x-a\) at every \(x\ne a\).

## Two coefficients at a radial zero

Fix \(x\) and put \(h=x-a\), \(Lz=C(x)(h,z)\) and \(Tz=J_h(h,z)\). Both operators are self-adjoint. The diagonal condition and its derivative in any direction \(w\) give
\[
 Lh=0,\qquad J_w(h,h)=-2Lw,\qquad J_h(h,h)=0.
\]
Take \(v=h+s w\) in the vector quartic. Write \(y=Lw\), \(f=C(w,w)\) and \(g=J_w(h,w)\), suppressing the fixed base point. Then
\[
 C(v,v)=2sy+s^2f,\qquad
 J_v(v,v)=2s(Tw-y)+s^2(J_h(w,w)+2g)+s^3J_w(w,w).
\]
The linear coefficient in the three weighted terms is respectively \(4L(Tw-y),-20Ly,-8Ty\). Therefore
\[
 LT-2TL=6L^2.
\]
Taking adjoints and subtracting gives \(LT=TL=-6L^2\).

For the quadratic coefficient pair the quartic with \(h\). In the first weighted term only \(4\langle y,Tw-y\rangle\) remains, since \(Lh=0\). In the second weighted term only \(20J_y(h,w,h)=-40\|y\|^2\) remains. In the last weighted term the remaining contributions are \(-8J_h(w,y,h)-8J_w(h,y,h)=-8\langle Tw,y\rangle+16\|y\|^2\). Hence
\[
 -4\langle Tw,Lw\rangle-28\|Lw\|^2=0.
\]
The operator identity gives \(\langle Tw,Lw\rangle=-6\|Lw\|^2\), so \(Lw=0\) for all \(w\).

This conclusion holds at every base point. Differentiating \(C(x)(x-a,z)=0\) now gives \(J_w(h,z)=-C(w,z)\). Fix \(w\) and set \(f=C(w,w)\). Pair the original, unexpanded equation \(Q_C(J)(w)=0\) with \(h\). The three terms are \(0,-5\|f\|^2,+4\|f\|^2\). Thus \(f=0\), and polarization gives \(C=0\).

The first step can also be used at a single point wherever both \(C(h,h)=0\) and \(w\mapsto DC[w](h,h)+2C(h,w)=0\) hold. It forces \(C(h,\cdot)=0\) at that point.

## Unparameterized radial segments

Away from \(a\) write \(C(x)(h,h)=\lambda(x)h\), where \(\lambda=\langle C(h,h),h\rangle/\|h\|^2\) is \(C^1\). Radial differentiation gives
\[
 J_h(h,h)=(\partial_h\lambda-\lambda)h.
\]
The quartic at input \(h\) becomes \(3\lambda(\partial_h\lambda-\lambda)h=0\). Thus \(\partial_h\lambda=\lambda\) where \(\lambda\ne0\), in the interior of the zero set, and by continuity on its boundary. Along each radial segment it follows that \(\lambda(a+t v)/t\) is constant. In particular \(C(a+t v)(v,v)\) is constant along that segment and equals \(C(a)(v,v)\) by continuity.

The vector \(C(a)(v,v)\) is therefore radial for every \(v\). On the connected unit sphere the scalar cubic \(\langle C(a)(v,v),v\rangle\) has zero tangential derivative. It is constant and odd, hence zero. Polarization gives \(C(a)=0\), and all the radial vector values of \(C\) vanish. The radial zero theorem finishes the argument. The dimension qualification matters here since every nonzero constant scalar connection in dimension one satisfies the fourth equation and has unparameterized straight geodesics.

## Scalar radial data and a sharp estimate

There is a weaker hypothesis on a star-shaped domain, valid in every dimension. If just the scalar function
\[
 \phi(x)=\langle C(x)(x-a,x-a),x-a\rangle
\]
vanishes throughout the domain, then \(C=0\). For real rational \(C\) this implication holds on an arbitrary nonempty regular open set and does not require that \(a\) lie in it.

Write \(F=C(h,h)\), \(G=J_h(h,h)\), and define \(A\) by \(\langle A,w\rangle=J_w(h,h,h)\). Cubic symmetry gives \(\nabla\phi=A+3F\). Pairing the quartic at \(h\) with \(h\) gives \(2\langle F,G\rangle=5\langle A,F\rangle\). For a fixed unit \(u\), set \(h=tu\) and \(R(t)=C(a+tu)(u,u)\). After division by \(t^4\), these identities give
\[
 t\frac{d}{dt}\|R(t)\|^2+15\|R(t)\|^2
 =5\left\langle t^{-2}\nabla\phi(a+tu),R(t)\right\rangle .
\]
If \(\phi=0\), the squared norm is \(c(u)t^{-15}\). Continuity of \(C\) at the center implies \(c=0\). On any regular positive interval of a generic line for a real rational field, the same equation gives that \(t^{15}\|R(t)\|^2\) is a constant rational function of \(t\). Positive and negative regular values of \(t\) then force the constant to vanish. Rational identity and the radial zero theorem finish this version.

When \(\phi\) is arbitrary, the same transport equation gives the sharp estimate
\[
 \|C(a+ru)(u,u)\|
 \le \frac52 r^{-15/2}\int_0^r t^{9/2}
       \|\nabla\phi(a+tu)\|\,dt .
\]
Indeed \(\|R(t)\|\) is locally Lipschitz. Where nonzero, divide by \(2\|R(t)\|\) and use Cauchy–Schwarz. At differentiability points where the norm is zero its derivative is zero, so the same inequality holds almost everywhere. Multiply by the radial integrating factor and integrate, using boundedness at the center. Every constant cubic field attains equality along each ray, since its gradient is \(3t^2 C(u,u)\).

The zero-data argument also holds on a punctured ball with \(C\) locally integrable to power \(p\) at the center if \(p\ge 2d/15\) and \(p>0\), where \(d\) is the ambient dimension. A nonzero \(R\) at any one direction is bounded away from zero on an open cap at a fixed radius. The exact \(t^{-15/2}\) norm on that cap makes \(\int \|C\|^p\) diverge for these exponents. Thus the affine-radial argument applies on the punctured ball itself.

## Lower-degree and pole consequences

The argument applies on any open cone to homogeneous rational fields of arbitrary real homogeneity degree wherever their real representatives are regular. In particular it removes the negative-degree exceptions left by the two homogeneous coefficients \(-4(k+6)\) and \(-2(k+5)\) in the earlier diagonal proof.

For an ordinary rational field satisfying both midpoint equations on a real open set, let \(k\) be its generic Laurent degree at infinity and \(H\ne0\) its top homogeneous part. On a generic real cone, rescaling by \(t^{-k}C(tx)\) converges in \(C^3\) locally to \(H\) as \(t\to\infty\), by rational expansion. Both equations are rational identities after clearing the denominators, so \(H\) satisfies the fourth equation. If \(k>0\), the twenty terms having four field factors and one derivative dominate in the sixth equation. The maximizing-input proof in PolynomialFields.md applies pointwise to \(H\) and gives \(k\lambda=0\) at a positive maximizing amplitude \(\lambda\), a contradiction. If \(k<-1\), the seven terms with two field factors and three derivatives dominate. At \(h=x\) their sum after using the quartic equals \(-k(k-1)(3k-1)H(x)(x,H(x)(x,x))/450\). Pairing with \(x\) forces \(H(x)(x,x)=0\). The radial zero theorem makes \(H=0\), a contradiction. Thus these explicit jet balances leave only degrees \(-1\) and \(0\). At \(-1\) the twenty and seven terms have the same weight. This particular balance does not separate them.

At a smooth, generically real hypersurface pole of any rational quartic solution, a local defining equation \(s\) would give \(C=s^{-m}A\), \(m>0\), with \(A\ne0\) at a generic pole point. The top normal term in the fourth equation then gives \(Q_A(ds\otimes A)=0\), contrary to the real self-symbol theorem. Consequently an ordinary rational quartic field whose reduced denominators have only irreducible factors with Zariski-dense smooth real loci has no denominator and is a polynomial of degree at most three. If both jets hold it is constant.

[Homogeneous degree argument](../HomogeneousDegree.md) · [Seven derivative terms](../ZeroValueFlatness.md) · [Twenty remaining terms](../PolynomialFields.md) · [Self-symbol](CharacterFields.md)

The quartic and sixth jet equations and original Euclidean connection setting are due to JD Jones. These radial conclusions are additional W100 arguments. The companion BigInt replay directly evaluates the original quartic in dimensions two through five, extracts the linear and quadratic coefficients by exact interpolation, and checks the final radial contraction. All 192 identities passed. The homogeneous specialization received a separate W403 coefficient check. Full Lean formalization of the new radial argument is pending.
