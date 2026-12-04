# Möbius images of finite-rank groups also force linearly many cross distances

Authors/reviewers: w32 / pr_audit; independently checked by claim_audit.
Date: 2026-12-04.
Status: ordinary proof using the previously reviewed Evertse–Schlickewei–Schmidt consequence.
No Lean verification or novelty claim.

## 1. Statement

Let G be a subgroup of C* of finite multiplicative rank r. Let
  f(z)=(alpha z+beta)/(gamma z+delta),
  alpha delta-beta gamma!=0,
be a Möbius transformation.

Let B be a finite set of finite values f(z), with z in G and gamma z+delta!=0. Let A contain at least two distinct finite complex points. Put
  H(r)=exp(18^9(r+1))+2.

Then
  |Delta(A,B)| >= (|B|-8)/(2H(r)).                    (1)
For nonempty B this also gives the uniform linear form
  |Delta(A,B)| >= |B|/(2H(r)+8).                      (2)

The bound is uniform in the Möbius coefficients, pin locations, group generators, and field degrees. The rank remains that of G; no conjugate-generator enlargement is used.

The pole is excluded from the domain, and only finite image points are counted.

## 2. Input for generalized circles

The companion [finite-rank-pinned-distance-obstruction.md](finite-rank-pinned-distance-obstruction.md) proves that each circle with nonzero center contains at most H(r) points of G. Its external input is Evertse–Schlickewei–Schmidt, Theorem1.1:
  https://arxiv.org/pdf/math/0409604v1

A nonhomogeneous line
  beta_0 z+conjugate(beta_0)conjugate(z)+c_0=0,
with beta_0!=0 and real c_0!=0, also contains at most H(r) points of G. Divide by -c_0 and apply the two-variable theorem to the injective homomorphic image z->(z,conjugate(z)), of rank at most r. Both summands are nonzero, so the equation is automatically nondegenerate.

It follows that a generalized-circle equation
  U|z|^2+V z+conjugate(V)conjugate(z)+W=0,             (3)
with U,W real, has at most H(r) solutions in G, except potentially when it is:

- a circle centered at the origin, so V=0; or
- a line through the origin, so U=W=0.

Indeed U!=0,V!=0 completes the square to a circle with nonzero center. Its radius squared may be negative or zero, giving no points or one point, which is harmless. If U=0,V!=0,W!=0, it is the nonhomogeneous line handled above. A nonzero constant equation has no points.

## 3. Pulling a pinned circle back through f

Fix a pin a and a squared radius R>=0. Clearing the nonzero denominator in
  |f(z)-a|^2=R
gives (3), with
  U=|alpha-a gamma|^2-R|gamma|^2,
  V=(alpha-a gamma)conjugate(beta-a delta)
      -R gamma conjugate(delta),
  W=|beta-a delta|^2-R|delta|^2.                       (4)

These coefficients depend affinely on R.

The equation cannot be identically zero. If gamma!=0, evaluation at the pole z=-delta/gamma leaves the nonzero squared numerator, by the nonzero determinant. If gamma=0, the leading coefficient is |alpha|^2>0.

Therefore the preceding classification is exhaustive. Since f is injective away from its pole, every nonexceptional original pinned-distance fiber contains at most H(r) points of B.

## 4. At most two exceptional radii per ordinary pin

Assume first gamma delta!=0.

The condition V=0 can hold for at most one real R, because its coefficient -gamma conjugate(delta) is nonzero. This covers all possible origin-centered-circle preimages.

The simultaneous condition U=W=0 can also hold for at most one R: already U=0 uniquely specifies R since gamma!=0. This covers origin-line preimages.

Thus for each pin a, at most two original Euclidean circles centered at a can have large fibers in B. Some parameters may not be nonnegative or may define empty preimages; including them only enlarges the harmless exceptional set.

### Affine case

If gamma=0, then alpha and delta are nonzero. In (4), U=|alpha|^2>0, so an origin line is impossible. Also
  V=alpha conjugate(beta-a delta)
vanishes only for the single special pin a=f(0)=beta/delta.

For every other pin there are no exceptional radii.

### Pole-at-origin case

If delta=0, then beta and gamma are nonzero. Now W=|beta|^2>0, so an origin line is impossible. Moreover
  V=(alpha-a gamma)conjugate(beta)
vanishes only for the single special pin a=f(infinity)=alpha/gamma.

Again all other pins have no exceptional radii.

As A has at least two distinct points, in either special case one may choose a pin outside this one-point exceptional set. It already yields |Delta(A,B)|>=|B|/H(r), stronger than (1).

## 5. Two pins control the remaining exceptional circles

Return to gamma delta!=0, and choose two distinct pins a_1,a_2 in A. Let E_i be the union of the at most two exceptional original circles centered at a_i.

No circle centered at a_1 can coincide with one centered at a_2. Any pair intersects in at most two points, including the degenerate point-circle cases. Therefore
  |E_1 intersect E_2|<=8.

Consequently
  |B minus E_1|+|B minus E_2|
    >=|B|-8.
At least one pin, say a_i, has at least (|B|-8)/2 points outside its exceptional circles. Every distance fiber on those points has size at most H(r), giving (1).

For nonempty B, there is at least one cross distance. Combining this fact with
  |B|<=2H(r)|Delta(A,B)|+8
gives
  |B|<=(2H(r)+8)|Delta(A,B)|,
which proves (2).

## 6. Consequence and limits

Balanced constructions with one color contained in Möbius images of uniformly bounded-rank multiplicative groups cannot achieve o(n/sqrt(log n)). The Möbius transformation may vary with n; the bound depends only on the rank.

The use of two pins is essential to the method. For example a Möbius transformation can send a unit-circle subgroup to a circle centered at a chosen single pin, producing one pinned distance.

The result does not apply automatically to arbitrary multivariable rational functions of group elements. In particular a product of an independently chosen Möbius-transformed radial parameter and an independent angular parameter need not be a Möbius image of one group element. Such a construction requires separate analysis.

This is an actual-distance statement and makes no lattice-volume, local-residue saturation, or growing-modulus asymptotic inference.
