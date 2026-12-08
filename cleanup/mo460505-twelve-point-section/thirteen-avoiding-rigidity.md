# A nonextendible 26-point arc carrying a 13-point section is rigid

**Theorem.** Let S be a 13-point Steiner triple section of a Steiner 2-(66,6,1) design, and let H be the points outside S that avoid all its section trisecants. If |H| = 13, the setwise stabilizer of S is trivial. Equivalently, every 26-point 3-arc that contains such a section and cannot be extended to a 27-point 3-arc has trivial setwise stabilizer.

The earlier [section extension calculation](https://github.com/tharunekam/math-work/blob/909f417a7e53043f76c8f08f9c14f1544fb448f1/research/math-fleet/workers/w247/mo460505/disjoint-plane-walks/split-arc-construction/section-extensions.md) determines the baseline incidence at thirteen. At each section point six of the seven fibers on H are pairs and one is a singleton. The singletons give a bijection S → H. Of the 40 points outside S ∪ H, two exceptional points lie on one section trisecant each and 38 ordinary points lie on two each. The two exceptional points share exactly one singleton-fiber block, whose section point is therefore fixed by the marked group. The earlier [faithfulness proof](https://github.com/tharunekam/math-work/blob/909f417a7e53043f76c8f08f9c14f1544fb448f1/research/math-fleet/workers/w247/mo460505/section-stabilizers/README.md) identifies that group with a subgroup of the section automorphism group.

## Odd avoiding sets exclude involutions

For every marked STS(13), a section involution fixes exactly three points. They form a section triple L by closure. The [parity proof](fixed-points-at-deficit-two.md) applies to both section types. Write L also for the physical six-block containing that triple. The three points of L outside S form an invariant odd set, so one of them, z, is fixed.

Every block through H meets S exactly once, since the thirteen blocks through an avoiding point must join it to the thirteen section points. If h in H were fixed, its block with z would therefore have a unique section point, which must be fixed. This point is on L. The block through it and z is L, contradicting h in H. Hence any marked involution acts without fixed points on H. In particular every odd value of |H| excludes involutions.

## Order three at thirteen

Suppose a marked automorphism g has order three. It fixes exactly one section point. Indeed its fixed set is closed under the Steiner product and its size is one modulo three. A proper closed subset has size at most six: the products of its points with one fixed outside choice must all be distinct and outside the subset and the chosen point. Four fixed section points are impossible because the other three points about any one of them would have to occur in pairs. Faithfulness excludes the identity action on S.

Every invariant section triple is an entire three-cycle of section points. There are only four such cycles. The number of invariant section triples is congruent to the total 26 modulo three, so exactly two are invariant. The two section trisecants through any fixed ordinary point must both be invariant, since an order-three action fixes their two-element set pointwise. Distinct blocks meet in at most one point. There is consequently at most one fixed ordinary point. Yet an order-three permutation of the 38 ordinary points fixes at least two. This contradiction excludes order three.

The two STS(13) automorphism groups have [orders 39 and 6](https://github.com/tharunekam/math-work/blob/909f417a7e53043f76c8f08f9c14f1544fb448f1/research/math-fleet/workers/w247/mo460505/disjoint-plane-walks/split-arc-construction/stabilizer.md). Order thirteen was already excluded here by the distinguished section point. We have excluded both remaining primes, proving the theorem for S.

For the arc statement, a 3-arc contains at most three points of every block. Its thirteen points outside the section must therefore belong to H. The earlier extension result proves |H| ≤ 14, with a 27-point arc S ∪ H when equality holds. A nonextendible 26-point arc carrying S must consequently be S ∪ H with |H| = 13. That same result proves a 26-point arc has at most one 13-point section. Therefore a setwise automorphism of the 26-point arc preserves S and is trivial.

## Other odd sizes

If an element of order thirteen preserves S, its action on S is regular. No section triple is invariant. Each point outside S ∪ H lies on between one and four section trisecants, since their triples are disjoint through any common exterior point. Such a point cannot be fixed: its nonempty incident set of fewer than thirteen trisecants would be invariant. Hence thirteen divides 53−|H|. Together with |H| ≤ 14 this permits only |H| = 1 or 14.

Combining this observation with the odd-set obstruction and the section group orders shows that for |H| in {3,5,7,9,11}, the marked stabilizer is trivial or cyclic of order three. For |H| = 12 the [separate rigidity theorem](section-rigidity.md) excludes every nonidentity element. These are restrictions on full designs realizing the given section parameters.
