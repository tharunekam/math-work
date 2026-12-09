# Supersingular elliptic quotients of the even-X fibre at 2

Over K=F_(4^k), the even-X Frey special fibre `w²+u³w=u` has the same number
of points as `z²+z=x⁵`, including the unique point at infinity on the latter.
For u nonzero use `x=1/u, z=w/u³`. The original model has one rational
point at u=0 and two above infinity, as the reciprocal chart shows. These
correspond to the unique point above x=infinity and the two points above x=0
on the Artin–Schreier model. The degree-five polynomial has a single pole of
odd order five, hence the quadratic function-field extension is totally
ramified at infinity. In local valuation terms, a place of ramification
index one would make the right-hand side have odd negative valuation and the
left side have even negative valuation. Thus the unique point is rational.

Write `A(v)=v²+v`. Choose d with A(d)=1 and set

    q=A(x),   s=z+(q+d)x.

Since `x⁵=(A(q)+1)x+q`, the equation on the quotient is

    E_d : s²+s=q³+dq.

The involution `(x,z)↦(x+1,z+q+d)` fixes q and s. The cover has degree
two, because adjoining x recovers z and the involution interchanges the two
distinct roots of A(x)=q. Replacing d by d+1 yields the conjugate quotient;
their s-coordinates sum to x. Each cubic is nonsingular: the derivative
with respect to s is one in the affine chart and the homogenized equation
is regular at [0:1:0]. Coefficient squaring exchanges the two cubics, giving
a bijection of their K-points.

For finite q let `a=q³+dq`. The source has R(q)R(a) points in the fibre.
The three double covers have R(q), R(a) and R(a+q) points, where R(r) counts
roots of A(v)=r. The index-two image of A gives the exact identity
R(q)R(a)+2=R(q)+R(a)+R(a+q). At infinity each of the three double covers
and the genus-two source has one point. After summing over the q-line,

    #C(K)=2 #E_d(K)−(|K|+1).

Both quotient curves have five F4-points. The elliptic Frobenius polynomial
is T²+4 and the genus-two polynomial is (T²+4)². Consequently

    #C(F_(4^k)) = 4^k+1                  for odd k,
    #C(F_(4^k)) = 4^k+1−4(−4)^(k/2)      for even k.

Together with the even-Y polynomial (T²+T+4)², this determines both
characteristic-two cases of the normalized Frey representation at a good
prime of norm four. The global representation and level-lowering hypotheses
in the registered signed Beal branch still require separate arguments.

The Lean file proves the reciprocal and quotient-chart identities, the
invariant coordinates and the recovery of x. Native checking is tracked
separately. The generic finite fibre identity is in ArtinSchreierFibreCounts.
The checked-in numerical run counts all points through F_(65536) and
independently tests every ordered coordinate pair through F_(256).
