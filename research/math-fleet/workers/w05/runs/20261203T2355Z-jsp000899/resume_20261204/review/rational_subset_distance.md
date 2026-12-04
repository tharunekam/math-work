# Rational angles on a subset suffice for many unrestricted configurations

Let a general-position planar set of n points contain r≥29 points on which *all triangle angles* are rational multiples of π. No angle involving a point outside this subset is restricted. Write d for the number of positive distances of the entire set, and q=floor(n/2). Then

    d ≥ min(q, r−12).

In particular the original distance inequality holds if r≥q+12. It also holds if 3r>4q+1, which is useful for smaller r: any 29-site rational-angle configuration may be extended to up to 43 points in arbitrary general position, while retaining the half-distance conclusion. On 100 points, a rational-angle subset of 62 suffices.

By the [29-site theorem](odd_angle_29.md), the r sites lie on a circle, possibly including its center. Let h be the number of subset sites on the circle, either r or r−1. Rotate and scale them to unit points a with one of them equal to 1. Each is a root of unity: for any two ring sites a,b choose a third c on that circle. The doubled bearing δ(v)=v/conj(v) satisfies δ(a−c)/δ(b−c)=a/b, a root of unity because the angle at c is a rational multiple of π. Only subset angles were used. If the entire ambient set lies on this circle and its center, the [circle-and-center distance argument](../concurrent_review/populated_circle.md) gives d≥q. Otherwise choose any ambient site p off the circle and different from its center.

The circle supplies at least floor(h/2) distinct old chord lengths: from a fixed anchor, at most two of the other h−1 sites can give the same chord. From p, at least ceil(h/2) different spokes occur, by intersecting two circles. If all spokes are distinct, d≥h≥r−1. Otherwise the line joining the center to p bisects a chord with distinct ends a,b. Its direction on the unit circle is represented by a square root of ab (up to sign), itself a root of unity. Rotate all angles into this bisector frame, with p having positive real coordinate R, where R≠1. Each shared positive length from the old-chord and spoke lists gives roots of unity X and Y satisfying

    R²−1−R(X+X⁻¹)+(Y+Y⁻¹)=0.

Here X records the ring site's position relative to the pin direction and Y is the ratio of the two ring endpoints of a chord. The Laurent polynomial has a Newton polygon of area 2 and cannot vanish identically on a one-dimensional translate of a subtorus: in a parametrization X=A t^u, Y=B t^v the constant R²−1 cannot cancel if both exponents are nonzero, and the two extreme terms of the variable with nonzero exponent cannot cancel if the other is zero. By [Beukers and Smyth, Cyclotomic Points on Curves, §4.1](https://www.maths.ed.ac.uk/~chris/preprints/beukers_smyth.pdf), there are at most 44 torsion pairs.

Each shared length yields the four choices (X or X⁻¹, Y or Y⁻¹), except that at an axis endpoint or a diametrical old chord a pair can be fixed under inversion. Distinct lengths yield disjoint choices. Each exceptional coordinate for a shared length costs at most two of the four. There are at most two spoke axis-end lengths (X=±1) and at most one positive chord of diameter length (Y=−1); Y=1 would give a zero chord. If I counts shared lengths we have 4I−6≤44, so I≤12. If the subset includes the circle center then there are no antipodal ring sites, and no sampled site can be on the line through p and the center, because the full set has no three collinear. Therefore every shared length yields all four choices, and I≤11.

Adding the two lower bounds for the two lists gives d≥h−I, since floor(h/2)+ceil(h/2)=h. With h=r the loss is at most 12, and with h=r−1 the loss is at most 11. This proves the first claim. This use of the torsion bound does not assume that the sample occupies a majority of any finite regular polygon or that it realizes all grid chords.

For the other sufficient condition, d≥floor(h/2)≥14 permits the [populated-circle bound](../concurrent_review/populated_circle.md) 3h≤4d+2 when such a p exists. If d≤q−1 this implies 3(r−1)≤4q−2, hence 3r≤4q+1. Its contrapositive proves the claim.

The hypotheses still impose a substantial restriction on a hypothetical counterexample. They do not show that a large rational-angle subset must exist in an arbitrary real configuration.
