# Ratio two: two remaining elliptic curves and certified auxiliary arithmetic

For an original length-five collision put `x=n+3`, `y=m+3`, and
`F(z)=z(z²-1)(z²-4)`. This packet treats the necessary equation
`F(y)=2F(x)` together with the original LCM defect restrictions.
It does **not** yet exclude this coefficient case completely. The exact
remaining obligation is a global upper bound on the ranks of two explicit
elliptic curves over the degree-15 pair field, or an alternative argument
that excludes points outside the saturations described below.

## Complete reduction to two twists

The projective rational direction `t=y/x` satisfies the genus-two
discriminant equation

    Z² = 9t⁶ + 32t⁵ - 100t³ + 32t + 36.

After `T=9t`, its monic sextic defines a root field of degree six with
reduced polynomial `X⁶+10X⁴-10X³+4X+10`. The fully certified ordinary
class number is one. With all places over `{2,3,5,509}`, the complete
S-squareclass space has dimension 13, its rational norm kernel has
dimension 9, and quotienting by five independent rational classes leaves
exactly 16 pair-norm classes. The homogeneous element `v-wθ` is used
for a primitive direction `T=v/w`; denominators are covered explicitly.

The five-term LCM defect and product equation at 2 and 3 retain only
indices 4 and 7. The 2-adic enumeration uses modulus 128, the 3-adic
enumeration modulus 81. An unresolved local squareclass component is
left free, so no precision failure is treated as an impossibility.
The independent replay confirms the same two classes.

Each class gives a quartic genus-one curve over the unordered-pair
field, together with an explicit rational point, an elliptic model and
inverse rational-direction map. The degree-15 field has signature
`(3,6)` and discriminant `10739674329760000000000000000`.

## Complete results inside the known saturations

| Twist | Independent generators | Every rational direction in the saturation |
| --- | ---: | --- |
| 4 | 3 | `-2`, `-1/2`, `-16/5` |
| 7 | 5 | `2`, `1/2`, `-4`, `8/7`, `-10/13` |

Here saturation includes every point whose nonzero multiple lies in the
generated subgroup, including torsion translates. This scope is
unconditional; extending it to the full elliptic group requires rank
upper bounds of 3 and 5 respectively.

The seven degree-one places above 701 give complete projective local
enumerations. The two calculations cover 5,904 and 5,888 residue tuples,
retain 24 and 20 first coefficient vectors, and end with exactly 6 and
10 signed control points. Unit minors of the logarithm matrices prove
independence and integrality of saturation coefficients. Unit minors
of the direction-difference matrices prove uniqueness at all deeper
levels. Infinity and the exceptional fibers of the birational map are
checked separately. An independent implementation reconstructs every
local logarithm by elliptic chords and all 1,308 local Taylor rows.
A second computation at 4679 uses all fifteen embeddings and confirms
the same points.

The necessary positive direction range is `1<t<2^(1/5)`. Among these
controls only `8/7` lies in it. At centers `(7g,8g)` the exact identity

    F(8g)-2F(7g) = -6g(g²-1)(141g²-4)

forces the positive integer scale `g=1`; those intervals overlap.
Thus the known saturations contain no original disjoint collision.

## Unconditional auxiliary-field certificates

The common cubic two-torsion extension of the pair field has absolute
degree 45. An exact integral permutation-lattice identity expresses
the identity modulo two as eight norm/restriction correspondences
through auxiliary fields of degrees `1,6,6,15,15,36`. These maps act on
actual field elements before quotienting by squares, and preserve both
S-units and even valuations outside S. Complete arithmetic in the
auxiliary fields would therefore supply the complete global descent
space. The identity alone gives no elliptic rank bound.

The following inputs are now unconditional:

| Auxiliary field | Proven result | Certificate |
| --- | --- | --- |
| Natural sextic | Ordinary class number 1; complete units | Full PARI certification |
| Outer sextic | Ordinary class number 2; odd S-class group | Class-quotient certificate, exact S-prime ideal equalities, Brauer proof |
| Unordered 3+3 field, degree 10 | Ordinary class number 2; S-class number 1; complete units | Exact exterior-cube construction and full PARI certification |
| Pair field, degree 15 | Odd ordinary and S-class numbers | Exact Brauer character identity and rigorous regulator reconstruction |
| Matching field, degree 15 | Odd ordinary and S-class numbers | Exact Brauer character identity and rigorous regulator reconstruction |

The degree-ten field supplies the smaller-field input in the last two
proofs. On all 720 elements of `S6`, the pair character plus the trivial
character equals the natural-six character plus the ten character;
the matching identity replaces the natural six by the outer six.
The corresponding zeta residues express the degree-15 class numbers
through regulators. Exact quadratic characters prove that the candidate
degree-15 unit lattices have odd index. Rational root isolation,
outward-rounded logarithms and determinant bounds enclose each relevant
rational ratio within `4*10^-131` of one. An unconditional Minkowski
class-number bound and an elementary lower regulator bound control its
denominator, forcing equality exactly. Neither provisional assertion
that a degree-15 class number is one is assumed or proved.

A separate reviewer uses different root bounds, exponential enclosures
for logarithms, a different deleted embedding row and fraction-free
determinants. It obtains the same oddness conclusions. The root replay
has actually re-executed the field, local, control, correspondence,
701-adic, degree-ten and Brauer verifiers, and checked their saved
outputs. It also re-ran the small-field certificates tied to the exact
unit arrays and checked all nine outer-field S-prime ideal identities.

## What remains open

The degree-36 auxiliary field has certified defining polynomial,
discriminant `2^56*5^38*509^18`, and signature `(0,18)`. A complete
unconditional description of its necessary S-squareclasses is missing.
Further work is isolating the exact component needed in the degree-45
descent. This checkpoint does not assume that the missing class-group
part vanishes, nor infer a Selmer or Mordell-Weil upper bound from
candidate units or known points.

The direct pair-field class-only certification ran for 300 seconds
without completing. Its failure receipt is retained. The successful
Brauer parity proof supersedes that particular obstacle, but does not
turn the timed-out computation into a successful certificate.

The original JSP-000550 assertion covers every positive interval
length. The full ratio-4/3 case at length five was completed in the
preceding checkpoint. Ratio two, the other five length-five ratios,
and the unrestricted original target remain open. No complete Justin
submission, prize, acceptance, upstream merge, or end-to-end Lean
solution is claimed. The 27 previously checked Lean sources remain
available unchanged.


## Proof and replay map

- [Sixteen-to-two descent](sources/general/ratio2/RATIO_TWO.md)
- [Independent finite-descent review](sources/search2/ratio2-review/REVIEW.md)
- [Complete known-subgroup analysis](sources/c/ratio2-controls/CONTROL_SATURATIONS.md)
- [Independent 701-adic reconstruction](sources/search2/ratio2-701-review/REVIEW.md)
- [Norm correspondences and their exact arithmetic scope](sources/search2/ratio2-rank-review/REVIEW.md)
- [Certified degree-ten field](sources/search2/ratio2-degree10/DEGREE_TEN.md)
- [Degree-fifteen parity proof](sources/c/ratio2-brauer/BRAUER_PARITY.md)
- [Independent parity proof](sources/search2/ratio2-brauer-review/REVIEW.md)
- [Root replay receipts](sources/root/ratio2-replay/)

The source tree preserves the original lane layout. It is also archived
as `../reproduction/ratio-two-sources.tar.gz`. Extract it over the previous
archives to reproduce the same paths. All frozen source manifests and
actual replay receipts are included; binaries are omitted.


## Subsequent descent checkpoint

The [new descent packet](../descent/README.md) records exact two-saturation,
the projected global norm kernel, the two candidate classes for true directions,
and their independent reviews. The global rank bounds remain unproved.
The complete coefficient 3 case is now proved by a separate rational-Jacobian
local obstruction, in [its own proof packet](../ratio-three/README.md).

## Corrected finite second covers

The [new review](../descent/CHECKPOINT_EIGHT_REVIEW.md) records the complete matching summand and exact local restrictions. The correct good-prime counts are 8 and 48; the earlier exploratory counts 4 and 32 are superseded. The rational points on these remaining covers are not classified.

## Complete exclusion of root class four

[Checkpoint ten](TWIST4_EXCLUSION.md) excludes class4 at every height,
using the rational Jacobian and compatible half coordinates. This removes
the need for a degree15 elliptic rank bound on that class. Class7 remains
open. The previous arithmetic and subgroup results above are retained.

## One remaining matching cover

[Checkpoint eleven](TWIST7_REDUCTION.md) leaves mask13975888 and four classes
modulo24 in rootclass7. Rational points on this cover remain unclassified.

## Prym rank update

[Checkpoint twelve](PRYM_RANK.md) certifies Prym rank at least four and local
full dimension at7 and11. It supplies no further center exclusion.

## Exact quartic covers

[Checkpoint thirteen](EXACT_QUARTIC_COVERS.md). The original remains open.

## Complete matching pairing

[Checkpoint fourteen](COMPLETE_MATCHING_PAIRING.md). The original remains open.
