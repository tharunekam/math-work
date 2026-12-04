# Independent review of the six visible-plane quartic constructions

Reviewed target: `w14_cubic_trace/next/quartic_residual_planes.md`. This
classifies the indicated plane complements, not all quartic divisors on the
column curve and not all isolated numerical completions.

## Plane classification

A rational degree-four parameter field is regular over Q. A plane omitting
one coordinate projects its quartic point onto a line section of a smooth
plane cubic. The projected field has degree dividing four and at most three,
so degree one or two. Recovering the omitted coordinate is a cube-root
extension. Its degree is one or three unless a nonreal constant cube root of
unity is introduced; the latter cannot lie in a regular rational parameter
field. None of these possibilities produces the required degree four.

For a fully supported plane, the visible complement of degree five is stable
under phase conjugation. Such a plane is unique because a line cannot meet
this smooth complete intersection curve in length five: a nonzero restricted
defining cubic bounds a line section by three. Three independent jet
conditions therefore determine it. The author's distinction between a
repeated infinity point, a finite point of multiplicity at least three, and
at least three distinct supports covers the possible multiplicities.

There is no hidden requirement that the generic plane have a prechosen
integral coefficient normalization at the closed point (103,7). Embed the
old rational function field into Q_103 by a transcendental value congruent
to seven. Properness of the dual projective space gives a nonzero integral
plane after scaling. The visible sections remain distinct and smooth, and
their generic contact orders can only increase on reduction. Thus the
single-fiber enumeration is a conservative necessary test even for a plane
whose original coefficients had a pole or common factor at that residue.

`root/quartic_plane_audit.py` independently builds exact binomial-series jets
and uses row reduction to find the planes, rather than the author's cubic
recursion and cofactor enumeration. It finds 19018 jet-determined planes
and exactly 122 conjugation-stable complements of degree five. It checks
generic omitted-coordinate projections using symbolic phase labels, not
accidental finite-field coincidences. It then uses exact Eisenstein integer
determinants on each remaining one-seed phase configuration. The counts
agree: 35 projected schemes of length at most two, six infinity-plane
patterns, three repeated-boundary patterns, 72 omitted-coordinate seed
planes, and six fully supported planes of shape X+Y-Z=1.

## Independent quartic discriminant

I derived the resultant directly from the two quadratics in x=X-1 and
t=(Y-1)/(X-1). Symbolic computation confirms it is exactly 9a^2 t^2 F(t),
with the stated quartic F. A separate discriminant factorization gives

    disc(F) = (6 c (a-b))^2 H(a,b,c),

where H is homogeneous of degree eight. Its 45 integer monomials are recorded
in `root/quartic_discriminant_audit.json`.

This isolates the square class before the moving-family substitution. The
independent PARI program constructs the cubed old coordinates directly as
rational functions of z=u^3, using cubed doubling rather than the author's
raw-root functions. For each seed and negative axis, after clearing a common
denominator the polynomial H has degree 2040 in z modulo 103, has nonzero
constant coefficient, and is coprime to its derivative. Substitution z=u^3
therefore yields exactly 6120 distinct simple geometric zeros. All six
results are in `root/quartic_discriminant_audit.log`, with source/output
hashes and the executed command in `quartic_discriminant_receipt.json`.

The square-class degree lower bound survives arbitrary common factors in a
coefficient model: reduction of a primitive squarefree representative cannot
increase the number of geometric odd places. Thus the characteristic-zero
quartic discriminant has at least 6120 odd places. A geometrically
irreducible four-sheeted cover ramifies at every such place, because the
sign character of its sheet permutation is the discriminant extension.
Riemann--Hurwitz gives genus at least 3057. This excludes a rational quartic
parameter field for all six planes.

The distinctness of the slope parameter t on the residual quartic is also
justified. Two distinct x values over one nonzero t would force the two
quadratics to have gcd of degree at least two; the Sylvester determinant
would then vanish at least to order two in t. That contradicts the proved
separability of F. Hence its field is the residual point field, rather than
a lower-degree quotient.

## Numerical positivity consequence

For arbitrary positive seed values, the displayed integral for G_s(x) shows
that G_s(a)/G_s(c) increases strictly with s for 0<a<c. This follows by
comparing the strictly decreasing ratio of the two positive densities on
the nested intervals. The equation G_s(a)+G_s(b)=G_s(c) first forces
c>max(a,b), and then has at most one nonzero real shift in the common
positive domain. Consequently one of these planes cannot contain two
additional positive columns. A third column off that plane is not excluded.

Full root solved: false. Official Lean checker passed: false.
