# Real exponential characters in the fourth midpoint equation

On a Euclidean space \(E\), write \(Q_B(J)\) for JD Jones's ordinary fourth midpoint equation, bilinear in the real cubic value \(B\) and its first derivative \(J\). For a real covector \(\xi\) and cubic \(D\) the W100 theorem in *RankOneSymbol.md* gives
\[
 Q_B(\xi\otimes D)=0,\quad \xi\ne0,\quad D\ne0
 \quad\Longrightarrow\quad
 \xi\in\operatorname{rad}(B),\qquad D\text{ is supported on }\operatorname{rad}(B).
\]
Consequently \(Q_B(\xi\otimes B)\ne0\) whenever \(B\) and \(\xi\) are both nonzero. This also follows at once from the uniform amplitude-symbol bound in *AngularVariationAtZeros.md*.

**Theorem.** A field whose components are rational functions of finitely many real exponential characters \(x\mapsto\exp(\xi\cdot x)\) is constant if it satisfies the fourth midpoint equation on a nonempty open set where it is defined. More generally, the corresponding equation over any real Hahn field of such characters has only constant solutions. For a finite real exponential polynomial with real polynomial tensor prefactors, the fourth equation eliminates every nonzero exponential frequency. If the sixth equation holds also, the remaining polynomial is constant.

The real coefficients and real exponents matter in the coefficient argument. The W403 worker independently checked the ordering, finiteness and separation of the frequencies in the rational case. The results here are W100 additions to the midpoint analysis.

## An elementary self-symbol calculation

The nonvanishing of \(Q_B(\xi\otimes B)\) for real \(B,\xi\ne0\) also has a direct proof, and its complex version constrains Fourier sums. Work over \(\mathbb C\) using the bilinear extension of the real inner product, put \(\theta(v)=\xi\cdot v\), \(F=B(v,v)\), \(f=B(v,v,v)\), and \(q=\xi\cdot F\). The self-symbol is \(5qF-2\theta B_vF\). On the hyperplane \(\theta=0\) its vanishing implies \(q=0\), since \(q\) is a scalar evaluation of \(F\). Write \(q=\theta h\) for a linear form with representing vector \(H\). Then
\[
 2 B_vF=5hF,\qquad \nabla(F\cdot F)=10hF,\qquad F\cdot F=5hf/2 .
\]
The last relation is Euler's formula. Differentiating it and comparing with the gradient relation gives \(hF=fH\). If \(h\ne0\), all values of \(F\) lie on the line of \(H\), and trilinear symmetry gives \(B=a h^3\) for a nonzero scalar \(a\). Indeed polarize \(F\) and use symmetry between its output and either input. Now \(q=\theta h\) forces \(\theta=a(\xi\cdot H)h\) and thus \(a(H\cdot H)=1\). But \(B_vF=a(H\cdot H)h F\), contradicting \(2B_vF=5hF\). Consequently \(h=0\) and the precise complex self-symbol criterion is
\[
 B(\xi,\cdot)=0,\qquad B(v,B(v,v))=0\quad\text{for every }v.
\]
Conversely these two identities give zero in the self-symbol. Over the reals they imply \(F\cdot F=0\) and hence \(B=0\).

In the complex multiplication \(L_x y=B(x,y)\), polarization of \(x(x^2)=0\) gives \(2L_x^2+L_{x^2}=0\) and \(L_xL_y+L_yL_x+L_{xy}=0\). Inserting \(y=x^2\) yields \(4L_x^3=0\). Thus \(\operatorname{tr} L_x=0\), which says the cubic is harmonic.

For a finite real Fourier sum of cubics any nonzero exposed frequency \(\xi\) has a complex coefficient \(B_\xi\) satisfying the complex self-symbol criterion, by considering its doubled frequency. It must thus be harmonic, annihilate the real frequency vector, and satisfy \(L_v^3=0\). A coefficient proportional to a real nonzero tensor cannot occur at such a vertex. In dimension at most two, \(\xi^\perp\) has dimension at most one, where there is no nonzero null self-symbol, so every finite Fourier solution is constant. In dimension three choose orthonormal real coordinates \(x,y\) on \(\xi^\perp\). A harmonic binary cubic is a linear combination of \((x+iy)^3\) and \((x-iy)^3\). Its gradient has zero bilinear square exactly when the product of those two coefficients is zero. Thus a nonzero exposed coefficient is a scalar multiple of one of the two cubes. This is a restriction on Fourier coefficients in dimension three and higher.

## Hahn coefficients

Let \(\Gamma\) be an additive subgroup of \(E^*\) with a translation-invariant total order. In the Hahn field \(\mathbb R((X^\Gamma))\), a series has well-ordered support. Define each derivative coefficientwise by
\[
 \partial_w(X^\gamma)=(\gamma\cdot w)X^\gamma .
\]
This preserves well-ordered support, and the usual finite convolution in each product coefficient proves the product rule. A cubic-valued series takes the form \(C=\sum_\gamma B_\gamma X^\gamma\), with real cubic coefficients. Finite-dimensionality makes the union of the coordinate supports well ordered. The coefficient of \(X^\sigma\) in its fourth equation is
\[
 \sum_{\gamma+\delta=\sigma} Q_{B_\gamma}(\delta\otimes B_\delta)=0 .
\]
This identity is interpreted as a vector polynomial in the independent input \(v\).

For a nonzero solution let \(\mu\) be its least exponent. The coefficient at \(2\mu\) is exactly \(Q_{B_\mu}(\mu\otimes B_\mu)\). The self-symbol bound forces \(\mu=0\). If there is another term, let \(\lambda\) be the least strictly positive exponent. Its equation gives \(Q_{B_0}(\lambda\otimes B_\lambda)=0\), since the derivative of \(B_0\) is zero. Thus \(\lambda\in N=\operatorname{rad}B_0\) and \(B_\lambda\) is supported entirely on \(N\).

At exponent \(2\lambda\) two positive exponents can sum to this value only when both equal \(\lambda\). The possible other summand is \(Q_{B_0}(2\lambda\otimes B_{2\lambda})\), where the coefficient may be zero. Evaluate at \(v\in N\). Every term of this other summand vanishes because \(B_0(v,\cdot)=0\). Hence \(Q_{B_\lambda}(\lambda\otimes B_\lambda)\) vanishes on \(N\). Its value there is exactly the fourth self-symbol on the Euclidean space \(N\), where the covector and the cubic are both real and nonzero. This is impossible. Thus every solution is constant.

## Rational functions and real algebraic germs

Let \(\Gamma\) be the group generated by finitely many frequencies. Distinct real exponential characters are linearly independent as functions on an open set. This follows by analytic continuation and restriction to a line on which their growth rates are distinct. Thus clearing a common denominator in the quasilinear equation turns a local solution into a formal identity in the real group algebra. The character derivations on this algebra are exactly those defined above. The fraction field embeds into the Hahn field for any group order, so the theorem applies.

Concretely one can choose a real direction giving distinct weights to all elements of the countable frequency group. On factoring out its dominant monomial, a nonzero denominator has a geometric-series inverse supported on a semigroup with finitely many generators of strictly positive weights. Only finitely many terms occur in any bounded weight interval. This gives the same first-frequency proof directly for rational functions.

There is also an ordered algebraic extension statement. Fix the monomial order and the associated leading-coefficient ordering of the rational character field \(K\). Any algebraic extension of \(K\) carrying that ordering embeds over \(K\) in \(\mathbb R((X^{\mathbb Q\Gamma}))\), by uniqueness of real closure and the real closedness of the Hahn field with divisible value group and real closed coefficient field. In characteristic zero each derivation on \(K\) extends uniquely to an algebraic extension, so the embedding is differential for every direction. The Hahn argument then forces the same conclusion. This extension applies to a real algebraic branch admitting such an ordering. An arbitrary local real branch need not extend to a given monomial ordering. For the real-closed Hahn-field theorem see David Marker, *Model Theory of Valued Fields*, section 5. [Lecture notes](https://homepages.math.uic.edu/~marker/valued_fields.pdf)

## Polynomial prefactors

Consider a finite sum \(C(x)=\sum_{\gamma\in S}e^{\gamma\cdot x}P_\gamma(x)\) with nonzero real polynomial cubics \(P_\gamma\). If \(S\) contains a nonzero frequency, its convex hull has a nonzero exposed vertex \(\mu\). The only pair in \(S\) with sum \(2\mu\) is \((\mu,\mu)\). Exponential polynomials with distinct exponents are independent over real polynomials on an open set. Indeed after restriction to parallel generic lines, a finite sum of one-variable exponential polynomials vanishing on an interval vanishes identically; successive comparison of the greatest growth rates kills each polynomial coefficient. Thus the separate equation at \(2\mu\) reads
\[
 Q_{P_\mu(x)}(\mu\otimes P_\mu(x)+DP_\mu(x))=0 .
\]
If \(d=\deg P_\mu\) and \(P_d\) is its leading homogeneous part, the degree \(2d\) coefficient is \(Q_{P_d(x)}(\mu\otimes P_d(x))=0\). The derivative term has degree at most \(2d-1\). Some real \(x\) has \(P_d(x)\ne0\), contradicting the self-symbol bound. Therefore the field is an ordinary polynomial. The W100 theorem for polynomial fields satisfying both fourth and sixth equations then gives constancy. [Polynomial theorem](../PolynomialFields.md)

The companion replay calculates the leading, first lower, and second lower frequencies directly from the original quartic. It includes examples where the first lower frequency survives because it lies entirely in a radical, and the second lower equation is the first one to detect it. The theorem and its extensions have written proofs. Their full Lean formalization is pending.


## Rational phases and rational coefficient functions

Let the finitely many phases be real rational functions \(P_i(x)\) on a real Euclidean space. Identify phases differing by a real constant by absorbing the constant exponential in the coefficient. Distinct phases modulo constants have exponentials linearly independent over \(\mathbb R(x)\). To prove this, restrict a hypothetical relation to a generic real line which preserves nonconstancy of all phase differences and nonvanishing of its nonzero coefficients. In one variable take a relation of minimal length, normalize one term to one, and differentiate. Minimality forces each remaining coefficient \(a(t)\) and phase difference \(p(t)\) to satisfy \(a'/a=-p'\). The derivative of a rational function has residue zero at every complex pole, while the logarithmic derivative of a rational function has its zero and pole multiplicities as residues. Thus \(a\) is constant and then \(p\) is constant, a contradiction.

It follows that **every rational function of exponentials of real rational phases, with constant real tensor coefficients, is constant if it solves the fourth equation on a nonempty regular open set**. Choose an ordered additive group of phases modulo constants and expand the rational expression as a group series over real coefficients. Rational dependence causes no ambiguity by the independence just proved. Formally differentiate each monomial as \(e^P dP\), with coefficients of the derivative in \(\mathbb R(x)\). At a nonzero least exponent the doubled coefficient would give the real self-symbol with covector \(dP(x)\) at every regular point; it is nonzero at a generic point. If the least exponent is zero, the constant-background proof above works with \(dP(x)\) in place of a constant frequency, taking a point where this covector is nonzero. The same single variable \(x\) is used in the two coefficient equations.

There is a variable-coefficient extension for **polynomial phases**. Let \(C\) be rational in \(x\) and the finitely many \(e^{P_i(x)}\), with real rational-function tensor coefficients. Use any translation-invariant group order and the associated rational series expansion over \(\mathbb R(x)\). A nonzero quartic solution has least group exponent zero. Denote that coefficient by \(B(x)\), and write \(B_b\) for its top rational homogeneous term at infinity. If the generic flattening ranks of \(B\) and \(B_b\) agree, then \(C=B(x)\) identically. In particular a constant zero-frequency coefficient suffices regardless of its rank.

Indeed, a least nonzero exponent \(\mu\) with rational coefficient \(A\) would give
\[
 Q_A(dP_\mu\otimes A+DA)=0 .
\]
Let \(a\) be the generic rational degree of \(A\) and \(m\ge1\) the polynomial degree of \(P_\mu\). Degree denotes ordinary growth along generic real rays and can be negative for rational tensors. The two terms have degrees at most \(2a+m-1\) and \(2a-1\); the first leading part is the self-symbol of the top rational cubic \(A_a\) and covector \(d(P_\mu)_m\). Both are nonzero at a generic real point, so the equality is impossible. A finite sum with arbitrary rational prefactors and polynomial phases already reduces to its rational part with no rank condition, by choosing a nonzero exposed vertex of the finite phase support and using this same doubled-coefficient argument.

For a series whose least group exponent is zero, the coefficient \(B\ne0\) obeys \(Q_B(DB)=0\). Suppose \(\lambda>0\) is the first subsequent exponent, with coefficient \(A\ne0\). Its equation is
\[
 Q_B(dP_\lambda\otimes A+DA)+Q_A(DB)=0.
\]
If \(b,a,m\) are the degrees of \(B,A,P_\lambda\), the leading term of degree \(b+a+m-1\) yields
\[
 Q_{B_b}(d(P_\lambda)_m\otimes A_a)=0 .
\]
Both derivative-only terms have degree at most \(b+a-1\). At a generic real \(x\), the rank-one symbol theorem puts the vector associated to \(d(P_\lambda)_m(x)\) and all three slots of \(A_a(x)\) in \(N_\infty=\operatorname{rad} B_b(x)\).

At exponent \(2\lambda\) let \(D\) be its coefficient, possibly zero. The terms coming from \(D\) are \(Q_B(dP_{2\lambda}\otimes D+DD)+Q_D(DB)\), where \(DD\) denotes the spatial derivative of \(D\). Restrict the quartic input to \(v\in\operatorname{rad}B\) on the open locus of maximal rank of \(B\). The first term vanishes identically. The second vanishes by the constant-rank background identities
\((DB_w)(v,v)=0\) for every \(w\), and \((DB_v)(v,z)=0\) for every \(z\), proved in RegularityAndComparison.md. Thus
\[
 Q_A(dP_\lambda\otimes A+DA)(v)=0 \qquad (v\in\operatorname{rad}B).
\]
Along a generic ray \(t x\), the normalized flattenings \(t^{-b}B(tx)\) converge to \(B_b(x)\). By the rank assumption their kernels converge to \(N_\infty\). Approximate each \(v\in N_\infty\) by vectors in \(\operatorname{rad}B(tx)\), divide the last identity by \(t^{2a+m-1}\), and take \(t\to+\infty\). This gives the zero self-symbol of \(A_a(x),d(P_\lambda)_m(x)\) on \(N_\infty\). Since both are entirely supported there and nonzero, its Euclidean self-symbol is nonzero, a contradiction.

Finally an ordinary rational quartic field with constant leading value \(B\ne0\) at infinity and generic rank equal to the rank of \(B\) must equal \(B\). If it differed, its first lower term would be a homogeneous rational field \(H\) of degree \(-j<0\), and its first equation would give \(Q_B(DH)=0\) on a generic cone. The frozen classification makes the part of \(H\) outside the three radical slots a polynomial on each connected regular neighborhood. Rational identity then makes that part a polynomial everywhere it is defined; its negative homogeneity makes it zero. The other part is zero as well: the curve \(t\mapsto C(x/t)\) is rational and regular near \(t=0\) on a fixed generic ray with value \(B\). The first nonzero coefficient \(H(x)\) of the curve is tangent to the smooth exact-rank manifold at \(B\), by any local defining functions for that manifold. Tangent cubics at \(B\) vanish on \((\operatorname{rad} B)^3\). This contradicts \(H\ne0\).

[Frozen finite-type classification](FrozenQuartic.md) · [Background normal-slot identities](RegularityAndComparison.md) · [Real rank-one symbol](RankOneSymbol.md)

These extensions have written proofs. The W403 worker independently reviewed the doubled-frequency and kernel-limit arguments, including the use of the mixed normal derivative of the background. New Lean formalization is pending.
