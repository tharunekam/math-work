# An eight-point odd-order torsion bound for the inhomogeneous diamond

Let F(x,y)=A+Bx+C/x+Ey+H/y have five nonzero complex coefficients. At most eight ordered pairs of odd-order roots of unity satisfy F=0. Orders can differ. For two noncentral observers at unequal radii over a regular odd polygon, equality of their squared spoke lengths has exactly this form. Both claims are sharp. The argument extends the W50 root worker’s cyclotomic doubling observation. The W50 formal-next and open-frontier workers independently obtained the projected resultant below.

Take any finite subcollection of solutions and its odd common root order n. Put K=Q(ζₙ) and σ:ζₙ↦ζₙ². The space of coefficient vectors of all five-term equations vanishing on the pairs is defined over K. If its complex dimension is one, normalize A=1. Gaussian elimination shows that all coefficients then belong to K. All selected solutions satisfy both F and G=F^σ(x²,y²). If the dimension is at least two the last paragraph gives at most four pairs. Equivalently one can use an extension of σ to an automorphism of C; the linear-space argument avoids needing that extension.

Set L=A+Bx+C/x, R=Ey, S=H/y, d=EH. Then R+S=−L and RS=d. Write D=A'+B'x²+C'/x², λ=E'/E², μ=H'/H², where primed coefficients are obtained by σ. Thus G=D+λR²+μS². If λ=μ, the univariate equation is D+λ(L²−2d)=0. Its coefficients at x and x⁻¹ are nonzero, and its Laurent width is four. There are at most four x and two y for each.

If λ≠μ then T=2D+(λ+μ)(L²−2d) satisfies

    P(x) = T²−(λ−μ)² L²(L²−4d) = 0.

This Laurent polynomial has width at most eight and is nonzero. If it vanished identically, L²−4d would be a square in C(x). For e²=d, the quadratics x(L±2e)=Bx²+(A±2e)x+C have no common root and both have nonzero constant. At least one has a simple root since the difference of the two discriminants is 8Ae≠0. This simple zero prevents a rational square.

For L≠0, the identity T=(λ−μ)L(R−S) uniquely determines R−S, hence y for a given x. At L=0 the same identity gives T=0, so both terms of P vanish to order at least two. There are at most two y for this x, which are charged to that double root. Multiplication by x⁴ gives the eight-pair bound. This also covers repeated eliminant roots and choices of nonreal coefficients.

In the dimension-at-least-two case, write an independent five-term equation as D₁+λR+μS=0 with D₁ supported in x⁻¹,1,x. If λ=μ then D₁−λL is a nonzero Laurent polynomial of width at most two and there are at most four pairs. Otherwise both R,S are individually determined Laurent polynomials supported in x⁻¹,1,x. Their product minus d has width at most four and is not identically zero, because otherwise L²−4d=(R−S)² would be a rational square. Each x gives one y in this last case.

## Sharp heptagonal instance with both observers strictly inside the circle

Write Cⱼ=ζʲ+ζ⁻ʲ for a primitive seventh root. Put p=C₁+C₂ and q=−C₂. We have p+q=C₁ and p(C₁−C₂)=q(C₁−C₃), as can be checked by reduction modulo Φ₇=1+x+⋯+x⁶. Thus the squared spoke rows 1+p²−pCᵢ and 1+q²−qCⱼ agree on {±1}×{±1} and {±2}×{±3}. All eight pairs are distinct. C₁ is between 6/5 and 5/4, and C₂ between −1/2 and −2/5, by the signs of z³+z²−2z−1 and the ordering of its three real cosine roots. In particular 2/5<q<1/2 and 7/10<p<17/20. The exact Z[ζ₇] replay checks all 49 spoke pairs. The previous 44-point Beukers–Smyth estimate applies without any restriction to odd order, while this eight-point strengthening requires odd roots and a nonzero constant.

This is a conventional algebraic proof. The separate arithmetic replay is exact. Neither is a native Lean receipt for the general torsion theorem.
