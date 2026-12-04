# Independent review: every cubic rational change of the (1,4,16) family

Reviewed source: `w14_cubic_trace/all_cubic_1416.md` and its ten-file frozen
evidence set. The full generic groups and degree pairings, the prior quadratic
report, and the descended-cube-value theorem are explicit prerequisites.
This is an ordinary mathematical and exact-arithmetic review, not a Lean
kernel receipt for the open nine-cube problem.

## Scope and geometric degree bounds

The conclusion excludes a generically new third column after any degree-three
rational map of parameter lines for the moving six-root strip (1,4,16).
Isolated numerical fibers, other strips, and higher-degree parameter changes
are not classified. A new column has degree three over the old field, and
each of its coordinates generates that extension: otherwise a cubed entry
would descend, contrary to the independently reviewed descended-value theorem.

The genus-1348 cyclic cover is disjoint from the rational parameter field,
since a positive-genus subfield cannot embed in a rational function field.
The tame ramification formula for a base change bounds the pulled-back
genus by 4048. The prior elliptic comparison gives weighted map degree at
most 24828, and consequently root-ratio degree at most 8996. On a Galois
closure, each of the three conjugate pair maps has degree at most one third
of the closure degree times 8996. The square-root triangle inequality for
degrees of elliptic maps gives trace degree at most 26988 after descent.
This works for a non-Galois cubic extension. The saturated degree Grams
15I, 255I, 240I give the stated three finite coefficient disks.

The original trace sieve treats all three splitting types of a rational
effective divisor of degree three: a cubic orbit, a quadratic orbit plus a
rational point, and a rational triple with repetitions. It includes affine
zeros and all infinity points. I reviewed its finite-field construction,
Frobenius orbit choice, elliptic group law, bitset indexing, coefficient
bounds, and simultaneous three-factor trace test. Its 736 surviving tuples
are candidates for a further argument, not purported point classifications.

## The two-zero trace argument

Two zero pair traces put the three conjugate projected points on two lines
over the old field. Their common coordinate generates the cubic extension,
so neither line can fix it. The remaining two coordinates are affine-linear
functions of it, placing the three original points on a line in projective
three-space. The infinity coordinate on this line is nonzero, and all four
coordinate forms are pairwise nonproportional: proportional forms would
make a root or a cube ratio descend, which recovers a cube value from a
nonzero known row gap. Four such binary linear forms have independent cubes
by the Vandermonde determinant. The two defining cubic equations therefore
restrict to independent cubics, yet both vanish on the same three distinct
points of a projective line and must be proportional. This contradiction
does not omit a degree drop or an infinity chart. It excludes 693 tuples and
leaves exactly 43.

## Independent finite-fiber census

`root/cubic_fiber_audit.py` is a separate implementation importing none of the
author's arithmetic code. It uses exact `Fraction` doubling for the old
roots, explicit polynomial-basis fields, algebraic inverse formulas,
Frobenius conjugation, and vectorized integer arithmetic. It uses a different
quadratic field basis and avoids the author's discrete-log multiplication.
Every nonzero field element is checked against its computed inverse.

At the nine selected prime/parameter pairs it enumerates the complete curve
over the prime, quadratic, and cubic fields, including its boundary. It then
enumerates all three splitting types of effective degree-three divisors.
For p=43 the point-orbit counts are 90, 702, 27774; for p=67 they are
117, 1836, 102825. All 43 selected fibers have zero cubic-orbit or mixed
preimages and exactly the reported number of rational triples. Every rational
triple is independently identified among the old phase sections, and its
characteristic-zero trace identity is checked by exact Eisenstein
coefficients and flex indices. The full certificate, including each actual
rational divisor, is `root/cubic_fiber_audit.json`.

## Independent contact jets

`root/cubic_contact_audit.py` constructs the invariant differentials from
binomial series for the two implicit cube roots. It integrates these series
formally and performs its own modular row reduction. At repeated points it
uses elementary symmetric parameters, so the linear columns are the signed
power-sum coefficients, rather than treating equal points as independent
coordinates. It checks all 75 old divisors in the 43 fibers: 63 are simple,
six have local length two, and six have local length three.

For the four distinct-point double contacts, a generic phase relation forces
rank two and the quadratic obstruction in the cokernel is nonzero. For the
two double contacts with a repeated infinity point, the expansion through
order four yields a nonzero quadratic coefficient in its second elementary
symmetric parameter. This explicitly handles the diagonal of the symmetric
product.

For each triple contact, the source divisor is an orbit of a coordinate
rotation with tangent characters 1, omega, omega-squared. The target tangent
characters have two trivial components and one nontrivial component. The
generic rank defect is exact; its kernel is nontrivial and its cokernel is
trivial. Hence the quadratic obstruction vanishes identically by equivariance.
The independent code solves for the necessary second-order correction and
finds a nonzero cubic obstruction in all six cases. Its normalizations differ
from the author's determinants, but the independently computed orders agree.
The complete receipt is `root/cubic_contact_audit.json`.

## Why the census is a generic exclusion

Choose a transcendental value in the indicated p-adic residue disk. This
embeds the old function field, with its quadratic constant extension, into
Q_p. Properness of the relative symmetric product gives a rational special
divisor for any generic rational divisor. The census exhausts every possible
special divisor in the relevant trace fiber.

Each listed divisor is an old integral section with the exact generic trace.
At its residue disk a unit Jacobian gives a unique lift when the contact is
simple. Otherwise a unit 2-by-2 minor eliminates two equations. The remaining
equation is z^m times a unit, with m=2 or 3: its constant term vanishes on the
section, its linear coefficient vanishes from the generic rank defect, and
its quadratic coefficient also vanishes identically in the order-three
cases. The computed leading coefficient is a unit. Thus no distinct Q_p
point can hide in any old singular disk.

The generic divisor must therefore equal an old divisor after this faithful
base extension, hence already over Q(omega)(u). An irreducible cubic divisor
remains irreducible after that quadratic constant extension, whereas the old
divisors split there. This is the final contradiction. The argument needs no
unproved assertion that the entire joint trace morphism is finite, and no
assumed global degree 27.

Conclusion: the complete cubic-family exclusion is independently supported.
**Full root solved: false. Official Lean checker accepted: false.**
