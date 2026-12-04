# Unit-circle contacts on three fixed real lines: the algebraic center cover

**Result.** For three *distinct* real supporting lines, the closure over
`C` of the ordered unit-circle contact triples is an irreducible surface
in the three line coordinates. Its reduced implicit equation has total
degree **6**. For two equal supports and a third distinct support, use
opposite intersection points on the repeated line: the reduced surface
for **distinct contacts** then has total degree **4**. These statements
concern the complex algebraic parameterization, not Zariski density of
the physically realizable real configurations. They establish neither
non-specialness nor an incidence estimate by themselves.

## 1. Independence of the radicals, including colliding offsets

For each distinct line choose a real unit normal `n_i`, orthogonal unit
direction `d_i`, and offset `b_i`, with equation `n_i·p=b_i`. Use the
coordinate `z_i=d_i·p`; the point is `p_i=b_i n_i+z_i d_i`. Extend the
dot product **bilinearly** over `C`. With center `c=(X,Y)`, the unit-circle
equation becomes

\[
 (z_i-d_i\cdot c)^2=D_i(c),\qquad
 D_i=1-(n_i\cdot c-b_i)^2.
\]

In each parallel class orient all normals consistently. In
`K=C(X,Y)`, the square classes of the `D_i` for distinct supporting lines
are independent. Indeed, take a nonempty subset, choose any parallel class
it meets, and choose its smallest selected offset `b`. The linear factor
`n·c−(b−1)` occurs with multiplicity one in the selected product. It
cannot be a second lower factor, since the supports are distinct, or an
upper factor from another selected offset, since that would require the
smaller offset `b−2`. Factors from other parallel classes are not
associates. The odd valuation rules out a square. This argument allows
the *other* branch factors to coincide; in particular it covers parallel
lines at distance exactly two and chains of such coincidences.

For `r` distinct supports, adjoining `q_i²=D_i` thus gives a field of
degree `2^r` over `K`. One elementary proof is induction: in a
multiquadratic extension the simultaneous eigenspaces for the independent
sign changes are the one-dimensional `K`-spans of the square-root
monomials. An element whose nonzero square lies in `K` is a simultaneous
eigenvector, so its square class is a product of the classes already
adjoined. The next independent class cannot have acquired a square root.

The corresponding polynomial algebra over `C[X,Y]` is free of rank `2^r`
by the successive monic quadratic equations. It injects into its generic
fiber, the field just described, and is therefore a domain. This defines
an irreducible affine cover of dimension two, finite over the center plane.
Writing `z_i=d_i·c+q_i` includes all independent sign choices in this
one complex cover; no separate irreducible surface for each sign is needed.

## 2. Rational inverse and image dimension

For three different supports, contact coincidence is nongeneric. Two
parallel distinct supports cannot share a point. For two intersecting
supports, a coincident contact must be their fixed intersection point,
which forces the center onto its unit circle, a proper curve in the center
plane. The finite cover dominates that plane. Hence a generic triple on
the cover consists of three distinct points.

The affine complex unit circle about any center is a smooth irreducible
conic: after translation, `(x+iy)(x−iy)=1`. No line can therefore contain
three distinct points of it. Write `Δ=det(p_2−p_1,p_3−p_1)`. On the
nonempty open set `Δ≠0`, the contact coordinates recover the center by
the nonsingular two-by-two linear system

\[
 2(p_i-p_1)\cdot c=p_i\cdot p_i-p_1\cdot p_1,\quad i=2,3.
\]

Then `q_i=z_i−d_i·c` recovers the radical coordinates. Thus the map from
the cover to its contact-coordinate image is generically one-to-one with
a rational inverse. Its closure is an irreducible two-dimensional
hypersurface in `A³`, not a curve. Tangency of one support merely makes
its two signs agree at that point; it does not invalidate the generic
inverse.

## 3. Exact degree for three distinct supports

Let `L_ij=(p_i−p_j)·(p_i−p_j)`. The polynomial

\[
 F=L_{12}L_{23}L_{31}-4\Delta^2
\]

vanishes on all unit-circle triples. Where `Δ≠0`, solving for the center
shows conversely that `F=0` means its squared radius is one. For example,
set `a=p_2−p_1, b=p_3−p_1`, and center-relative vector `u=c−p_1`.
The two equations `2a·u=a·a` and `2b·u=b·b` give
`4Δ²(u·u)=(a·a)(b·b)((a−b)·(a−b))`. Thus every such zero comes from
the cover. The top degree-six term is the product of the three nonzero
homogeneous quadratics `(d_i z_i−d_j z_j)·(d_i z_i−d_j z_j)`; the
determinant-squared term has degree at most four.

There is no extra hypersurface component at `Δ=0`. On that locus `F=0`
requires an isotropic difference or coincident pair. A coincidence on
distinct supports fixes the common point and two of the three line
coordinates, leaving dimension at most one. With three distinct collinear
points and an isotropic difference, their common line must be isotropic.
There are two complex isotropic directions; for each, its parallel lines
form a one-parameter family. Each such line meets each nonisotropic real
support in exactly one point. This exceptional triple locus also has
dimension at most one. Consequently `F` is a constant times a power of
the irreducible defining equation of the cover image.

That power is one. Fix generic first and second contact points. Their
squared separation is neither zero nor four, so there are two distinct
unit-circle centers through them. Both circles cut the third support in
two distinct points generically: the exceptional centers for tangency to
that support lie on two lines, and for each center there are finitely many
ordered choices of the first two contacts. Their projected exceptional
pairs thus have dimension at most one. The third support generically
contains neither first nor second contact. The two circles have no other
common point (their difference gives the line through the first two), so
the four possible third line coordinates are distinct. For this generic
pair, `F` is quartic in the third variable, with leading coefficient
`L_12≠0`. Four distinct roots imply it is not a proper power. Hence `F`
itself, up to a constant, is the reduced irreducible equation of degree six.

## 4. Repeated support and real exceptions

If supports 1 and 2 are the same line `L`, use **one** radical `q` for it:
`z_1=d·c+q`, `z_2=d·c−q`. The equal-sign choice gives the same physical
point twice and must be excluded when counting distinct contacts. Opposite
signs include both orderings via `q↦−q`; they are distinct generically,
away from `q=0`. With the third support `M≠L`, the two independent radicals
give a degree-four cover of the center plane. Generically the third contact
is off `L`, and the same circumcenter argument is a rational inverse.

In common line coordinates, `L_12=(z_1−z_2)^2` and
`Δ²=(z_1−z_2)^2(n·p_3−b)^2`. Dividing out the invalid full diagonal
factor gives

\[
 E=L_{13}L_{23}-4(n\cdot p_3-b)^2.
\]

It has total degree four. Its possible exceptional set at `Δ=0` is at most
one-dimensional: on `z_1=z_2`, the restriction of `E` is a nonzero
polynomial (its quartic leading part is nonzero); if `p_3∈L` then
`M≠L` fixes `p_3` or makes this impossible, and `E=0` forces coincidence
with one of the first two points on their nonisotropic line. Off `Δ=0`
the inverse gives exactly the opposite-radical cover. The same generic
first-pair/four-distinct-third-roots argument excludes a proper power.
Thus the reduced irreducible equation is `E`, not the degree-six
polynomial with its diagonal factor.

If all three supports coincide, a unit circle has no three distinct
contacts. If two parallel supports are more than two units apart, there
is no real circle meeting both; at distance exactly two, any such real
circle is tangent to both and its center lies on the midline. The complex
cover and degree computations above remain valid, but one must not infer
that a real triple family fills an open real surface in those cases.
Shifted branch-factor coincidences at separation two cause no additional
square-class exception. These algebraic facts do not certify that an
irreducible contact surface avoids the additive exceptional case of an
incidence theorem; that requires a separate argument.
