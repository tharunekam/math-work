# Denominators of integral inputs on minimal elliptic models

Let \(a,b,c\) be distinct positive integers with \(\gcd(a,b,c)=1\). Set \(g=\gcd(|a-b|,|a-c|)\), and let \(s(g)\) be the largest positive integer whose square divides \(g\). For **every** integral input \(n\) with \((1+an)(1+bn)(1+cn)=y^2\), its abscissa \(X\) on any global minimal integral Weierstrass model satisfies
\[
                       4s(g)^2 X\in\mathbb Z.
\]
If \(g\) is squarefree and at most one of \(a,b,c\) is divisible by four, then **\(X\) itself is integral**. Thus every one of the positive inputs on such a coefficient triple appears as an integral point on its minimal model. The result is independent of the conductor and input height. The primitive hypothesis preserves the six-input existence question, since dividing coefficients by their common factor and multiplying every input by it preserves every product.

Start with the integral equation \(V^2=(U+ab)(U+ac)(U+bc)\) and the point \((U,V)=(abc\,n,abc\,y)\). A change to a global minimal equation gives \(U=d^2X+r\), with \(d>0\) and \(d,r\) integers. It suffices equivalently to take the integral changes over each local ring. The usual formulas give the minimal-to-integral scaling of the discriminant by \(d^{12}\). [Minimal integral changes of coordinates, Silverman, Chapter VII, §1](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf#page=202)

Write the minimal model with standard coefficients \(a_i'\) and \(b_i'\). The three rational points of order two have rational abscissas \(X_i\), and \(4X_i\) are integers because they solve the monic equation
\[
 z^3+b_2'z^2+8b_4'z+16b_6'=0 .
\]
Fix a prime \(\ell\), set \(h=v_\ell(d)\), \(\delta=v_\ell(4)\) and \(L=\max(0,2h-\delta)\). If \(L>0\), transforming the three torsion abscissas gives a common residue
\[
                      -ab\equiv-ac\equiv-bc\equiv r\pmod{\ell^L}.
\]
When all coefficients are units modulo \(\ell\), these congruences imply \(\ell^L\mid g\). Both \(2h\) and \(\delta\) are even, so \(2h\le\delta+2\lfloor v_\ell(g)/2\rfloor\), including the case \(L=0\). The integral numerator \(U-r\) then gives the required lower bound on \(v_\ell(X)\).

Suppose a coefficient is divisible by \(\ell\) and \(L>0\). Exactly two coefficients are divisible by \(\ell\): one alone leaves one of the three products a unit and the others nonunits, and three contradict primitivity. Write \(a,b\) for the two nonunits and \(c\) for the unit after reordering. Then the differences \(a(c-b), b(c-a)\) show \(\ell^L\mid a,b\). Hence \(\ell^L\mid r,U\) and \(v_\ell(X)\ge-\delta\). If \(L=0\), this last inequality is immediate from \(U=d^2X+r\). Combining primes proves the first assertion. More generally, if the three 2-torsion abscissas are integral at 2, the same proof takes \(\delta=0\) there and gives \(s(g)^2X\in\mathbb Z\).

## Integral transfer for squarefree coefficient differences

At odd primes the first assertion already suffices. At 2 a rational point on an integral Weierstrass model has either integral abscissa or strictly negative **even** abscissa valuation. Indeed if \(v_2(X)=-m<0\), the leading term on the right has valuation \(-3m\). The ordinate must have valuation \(-l\) with \(l>m\), after which the ordinate-square term strictly dominates the other terms on the left, giving \(2l=3m\).

At least two of the rational 2-torsion abscissas on the minimal model are integral at 2. If \(a'_1\) is even, \(4\mid b_2'\) and the monic cubic above excludes odd \(z\) modulo two and \(z=2\bmod4\) modulo sixteen. If \(a'_1\) is odd, modulo two the cubic is \(z^2(z+1)\). The three integral roots therefore consist of one odd root and two even roots, and a root \(z=2\bmod4\) is impossible modulo eight.

Assume \(g\) is squarefree and at most one coefficient is divisible by four. If \(h\ge2\), then \(L=2h-2\ge2\). With all coefficients odd the congruence \(2^L\mid g\) contradicts squarefreeness. With an even coefficient the earlier argument forces two coefficients divisible by \(2^L\), also impossible. Thus \(h\le1\). For \(h=1\), at least two original pair roots equal \(r\bmod4\). If a coefficient is even, at least two pair roots are even, hence \(r\) is even and \(U=abc\,n\) is even. If all coefficients are odd, those pair roots and \(r\) are odd, and all three differences \((-ab)-r,(-ac)-r,(-bc)-r\) are even. All three minimal torsion abscissas then have valuation at least \(-1\), so all are integral by the even-valuation argument. This would give \(4\mid g\); hence the all-odd case cannot have \(h=1\). In the even case \(v_2(X)\ge-1\) likewise forces integrality.

## A positive example requiring the factor four

The primitive triple \((1,60,124)\) has \(g=1\). At \(n=40\) the product is \(22099^2\). Use the integral Weierstrass equation
\[
 Y^2+XY=X^3+477X^2+5615X+14888
\]
with \(U=16X+4,\ V=64Y+32X\). Its \(c_4\) is odd, so this model is minimal at 2. The input \(40\) has \(X=(7440\cdot40-4)/16=74399/4\). Changes between minimal models preserve this denominator at 2. This shows why the unrestricted denominator bound can require four even with \(g=1\).

For the [Cremona census](CremonaOriginCensus.md), any six-input example in the indicated squarefree and divisibility class, with a conductor covered by the census, would therefore require an integral point missing from the published minimal-model lists. This corollary relies only on the stated finite census and the coordinate transfer; absolute completeness of those lists remains a separate question. [Cremona's completeness qualification](https://johncremona.github.io/ecdata/)
