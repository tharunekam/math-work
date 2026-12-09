# The two elliptic quotients of the even-Y fibre at 2

The even-Y special fibre of the signed (5,3,p) Frey curve has affine equation
`w²+(u³+1)w=1` and two points above infinity. Over every K=F_(4^k) it has
exactly

    #C(K) = 2 #E(K) − (|K|+1).

Here E is the smooth elliptic curve `y²+xy=x³+d x²+d x`, where d is either
primitive cube root of unity. This gives the entire local zeta numerator, including
both conjugate traces, from a single ordinary elliptic curve.

## Maps

Put `A(v)=v²+v`. On the open chart set `z=1/(w+1)` and `t=u/(u+1)`.
The curve becomes `A(z)=1/(1+u³)=t+1/(q+1)` with `q=A(t)`.
Indeed `(t+1)^3=t(q+1)+1` in characteristic two. If `c²+c=1`, put
`s=z+ct`. Now `A(s)=1/(q+1)+c² q`. The order-two transformation
`(t,z)↦(t+1,z+c)` preserves the source and fixes q and s. Adjoining t
recovers the source via `t²+t=q` and `z=s+ct`. Its nonidentity automorphism
changes t by one, so the function-field degree is exactly two.

With `d=c²`, `x=d(q+1)` and `y=xs`, the quotient is
`y²+xy=x³+d x²+d x`. Its discriminant is `d²≠0`. Replacing c by
c+1 gives the other elliptic quotient. At the same q the sum of their two
s-coordinates is t, and either one then determines z. Coefficient squaring
exchanges the two cubics. Coordinate squaring is a bijection on every finite
extension here, so they have equal point counts.

## All finite extensions

Write R(a) for the number of `v∈K` with `A(v)=a`. The additive homomorphism
A has kernel {0,1}. Its image has index two. Consequently, for all a,b,

    R(a)R(b) = R(a)+R(b)+R(a+b)−2.

If both elements are in the image the two sides equal four. If exactly one is
in the image both sides vanish. If neither is in the image their sum belongs to
the image and both sides again vanish.

For a finite q different from 1 let `a=1/(q+1)+d q`. The fibre of C has
`R(q)R(a)` points, those of the two elliptic curves have `R(a)` and `R(a+q)`,
and the t-line has `R(q)`. These descriptions hold also at q=0. Its t-roots
are 0 and 1, corresponding to u=0 and u=infinity. Over t=1 the two z-roots
of `A(z)=0` index the two regular points above u=infinity. The integral
infinity chart in `FreyAtTwoModel.lean` has exactly two such points.

At q=1 the t-line has two rational points, the primitive cube roots. The map
to the u-line gives the other two roots of u³=1; in the original chart
w²=1 has the unique solution w=1 for each. Each elliptic cubic has the single
point x=y=0 above q=1. At q=infinity the t-line has one point, giving u=w=1
on C. Each cubic has its single point at infinity. Thus in both exceptional
fibres the same relation holds: C equals the sum of the three double-cover
counts minus two. Summing over the full projective q-line and using that the
projective t-line has |K|+1 points proves the formula.

For F4 each elliptic cubic has six points, and its Frobenius polynomial is
`T²+T+4`. In particular if `S₀=2, S₁=−1, Sₖ=−Sₖ₋₁−4Sₖ₋₂`, then
`#C(F_(4^k))=4^k+1−2Sₖ`. The genus-two Weil polynomial is
`(T²+T+4)²` and the two degree-two traces over F4 are both −1.

## Verification scope

`FreyEllipticQuotients.lean` contains polynomial identities, the two
quotient maps, their involutions, the Weierstrass equations and coordinate
reconstruction. Native verification is tracked separately. `ArtinSchreierFibreCounts.lean` derives the index-two image and three-cover
fibre count in every finite binary field. The assembly over the projective
q-line and the identification of the exceptional fibres are proved in prose above. The independent
finite-field program counts both original cubics and the original Frey curve,
checks every fibre identity and the predicted recurrence up to F_(65536), and
also enumerates every ordered pair of field elements directly up to F_(256).
The local calculation supplies the even-Y Frobenius polynomial. Establishing
the required global residual CM representation remains necessary for the
registered Beal implication.
