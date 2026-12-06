# Four positive inputs in the marked saturation for every resonant square height

Fix any odd \(h\ge3\). On the resonant family of ResonantSquareHeight.md the rational polynomial abscissas in the generic saturated marked group are exactly
\[
 0,\qquad H=h^2,\qquad V=gu_{j+1},\qquad R=gw/(HE),\qquad U=gu_j .
\]
Consequently for every sufficiently large eligible integer \(T\), the saturated marked group on the specialized curve has precisely those four positive integral inputs. Any fifth positive input supplies a fourth independent rational point. This holds for every fixed \(h\); the threshold may depend on \(h\) and is not evaluated. The curve may have additional sections outside this rational span. For \(h=3\) the separate complete polynomial calculation also treats those sections.

The passage from polynomials to points on every sufficiently large specialized fiber is proved in ResonantSaturatedFibers.md. For \(h=3,5,7,9\) the polynomial claim is already checked by ResonantH3AllPolynomialSections.md and ResonantMarkedPolynomialCensus.md. We give a uniform proof for every \(h\ge11\).

## A polynomial word at infinity

Use the positive real logarithm
\[
 \ell(X)=\frac12\int_X^\infty\frac{dx}{\sqrt{(x+1/A)(x+1/E)(x+1/C)}} .
\]
ResonantGenericRankAndCharts.md proves that only \(0,H\) are constant and the only possible degrees of a nonconstant marked-span polynomial are \(2h-4,2h\). On the single rational line of \(U\), the unique nonconstant polynomial abscissa is \(U\); this gives the degree-\(2h\) case. On the line of \(V\) it is \(V\). For each other degree-\(2h-4\) word, the period and constant-height terms disappear as in that proof. There are nonzero rational constants \(a,b\) with
\[
                      \ell(X)=a\,\ell(V)+b\,\ell(U)
\]
up to simultaneous sign. All three abscissas are positive for \(T\) sufficiently large. In the local coordinate \(z=1/T\), the logarithms of \(U,V\) are odd series: their reciprocal square roots are odd powers \(z^h,z^{h-2}\) times units in \(z^2\), and the three coefficients are even in \(T\). The inverse logarithm is odd in its argument and depends on \(T\) through even rational functions. Therefore \(X\) is even if it is polynomial in \(T\). As \(N=1+2HE\) is a nonconstant affine function of \(T^2\), \(X\in\mathbb Q[N]\).

Write
\[
 n=h-2,\quad B=(h^2-1)/2,\quad \alpha=N+\sqrt{N^2-1},\quad q=\alpha^{-1}.
\]
Thus \(N=(q+q^{-1})/2\), so the polynomial \(X(N)\) is a Laurent polynomial invariant under \(q\leftrightarrow q^{-1}\) of pole order \(n\). Define
\[
 M=\frac{[(B-h)-(B+h)q]^2}{(1-q^2)^2},\qquad
 \sigma_0=4q\left(\frac{B^2}{(1+q)^2}+\frac{h^2}{(1-q)^2}\right)=1/A+1/E.
\]
Here \(A=(N+1)/(2B^2)\), \(E=(N-1)/(2h^2)\). For an adjacent abscissa indexed by \(-r\), the first Pell coordinate is
\[
 2P_{-r}=(1-\sqrt{A/E})q^{-r}+(1+\sqrt{A/E})q^r,\qquad
 \sqrt{A/E}=\frac hB\frac{1+q}{1-q}.
\]
Expanding \((P_{-r}^2-1)/A\) for \(r=(h-1)/2,(h+1)/2\), respectively, gives
\[
 V=q^{-n}M-\sigma_0/2+O(q^{n+2}),\qquad
 U=q^{-h}M-\sigma_0/2+O(q^{h+2}).
\]
In both cases the omitted summand is precisely \(q^{n+2}\) or \(q^{h+2}\) times \([(B+h)-(B-h)q]^2/(1-q^2)^2\).

Put \(\sigma=1/A+1/E+1/C=\sigma_0+O(q^h)\). The elliptic integral at large \(x\) gives
\[
 \ell(x)^{-2}=x+\sigma/3+O(\sigma^2/x).
\]
It follows by expanding \(a\ell(V)+b\ell(U)\) and inverting its square that
\[
 X=q^{-n}F(q)+G(q)+O(q^{n+2}),\quad
 F=\frac{M}{(a+bq)^2},\quad
 G=-\sigma_0\left(\frac{a+bq^3}{6(a+bq)^3}+\frac13\right).
\]
Indeed the common additive correction in \(\ell(V)^{-2},\ell(U)^{-2}\) is \(-\sigma_0/6\) through the needed order. Relative to \(q^{-n}M\) the two inverse squares differ in leading size by \(q^{-2}\), so their additive corrections enter the squared inverse with coefficients \(a,bq^3\). Terms quadratic in that correction cost \(O(q^{n+2})\). Finally subtract \(\sigma/3\) to recover \(X\).

## Reflection of finitely many Laurent coefficients

For a rational function analytic at zero denote its \(j\)th Taylor coefficient by a subscript \(j\). Because \(G(0)=0\) and because the positive and negative coefficients of \(X(N)\) agree, we have
\[
                F_{n+j}-F_{n-j}+G_j=0,\qquad 1\le j\le n.
\]
Suppose first \(y=-b/a\notin\{0,1,-1\}\). Both \(F,G\) are proper rational functions. Their Taylor coefficients are sums of terms \(P(j)c^j\) for the reciprocals \(c\) of their poles; a pole of order \(m\) contributes a polynomial of degree at most \(m-1\). Properness ensures this formula also gives the constant coefficient at index zero. Extend the expressions for \(F_{n+j}\) and \(F_{n-j}\) to all integer \(j\) by their exponential-polynomial formulas. Their combined expression with \(G_j\) satisfies a constant-coefficient recurrence of order at most nine. Its nonzero characteristic roots are \(1,-1\) of multiplicities at most two each, \(y\) of multiplicity at most three, and \(y^{-1}\) of multiplicity at most two. Since \(n\ge9\), consecutive zeros force this recurrence sequence to vanish everywhere.

However at \(q=1/y\) the third-order pole of \(G\) is genuine. The number is real and distinct from \(0,\pm1\), so \(\sigma_0\ne0\), and \(a+bq^3=a(1-q^2)\ne0\). This gives a nonzero quadratic-in-\(j\) coefficient on \(y^j\); both \(F\) terms contribute degree at most one on that root. The distinct exponential-polynomial sequences are linearly independent. This contradiction proves \(b=\pm a\).

In these two cases the same recurrence step applies. The pole of \(F\) at the extra denominator root has order at most four. In \(G\), \(a+bq^3\) vanishes there, giving total order at most four as well. The other pole has order at most two, hence the sequence has order at most six and vanishes identically. At \(b=a\) look at the root \(1\). The double-pole coefficients of \(F\) and \(G\), using denominators \((1-q)^2\), are respectively
\[
 \frac{h^2}{4a^2},\qquad -4h^2\left(\frac1{24a^2}+\frac13\right).
\]
The coefficient of \(j\,1^j\) in the reflection identity is thus \(h^2(1/(3a^2)-4/3)\). At \(b=-a\) use the root \(-1\) and denominators \((1+q)^2\). The two double-pole coefficients are \(B^2/(4a^2)\) and \(4B^2(1/(24a^2)+1/3)\). Since \(n\) is odd, the \(F\) difference has the opposite sign, giving \(B^2(-1/(3a^2)+4/3)\). Both require \(a^2=1/4\).

## The two possible half-sum classes

It remains to enumerate \(2P=\pm V\pm U\), allowing either orientation of the physical logarithms. The equality is exact on a real tail and hence as rational sections. By ResonantMarkedGroup.md, \(V=U+2P_0\), where \(P_0=(0,1)\); put \(S=U+P_0\), with \(x(S)=1/(HEC)\). Up to sign these half-sums are precisely \(P_0+E[2]\) and \(S+E[2]\). Translation by the two-torsion root \(-r\) gives
\[
             x'=-r+\frac{(r'-r)(r''-r)}{x+r},\qquad
             \{r,r',r''\}=\{1/A,1/E,1/C\}.
\]
For \(x=0\) or \(1/(HEC)\), both translations at \(r=1/A,1/E\) tend to zero as \(T\to+\infty\). The identity translation also stays bounded. Translation of \(P_0\) at \(r=1/C\) gives the regular abscissa \(R\). Translation of \(S\) there is
\[
     \frac{H(C-A)(C-E)-B^2A^2}{B^2 A^2 C},
\]
using \(HE+1=B^2A\). At a zero of \(C\) the numerator is \(-A\). The polynomials \(A,C\) have no common zero because \(C=E=-1/H\) at both roots of \(A\). Thus the displayed rational function has a finite pole and is not polynomial. This completes the half-sum enumeration and the general theorem.

The companion verify-resonant-laurent-reflection.cjs checks 664 coefficients of the adjacent and regular section expansions over the prime field of order 10007, together with 384 sampled reflection tests. The recurrence proof above supplies the uniform statement in characteristic zero.

W122 supplied the marked Pell construction and the saturation-height method. W100 derived the square-height resonant family, its exact half-sum identities, and the finite Laurent reflection proof. W122 and W403 independently checked the logarithm coefficients, recurrence multiplicities and both pole signs.
