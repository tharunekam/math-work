# A 13-point section with twelve avoiding directions has marked stabilizer of order at most two

Take a 13-point Steiner section S in a 2-(66,6,1) design with exactly twelve points H avoiding its trisecants. A point outside S ∪ H is exceptional if it lies on one section trisecant and ordinary if it lies on two. There are four exceptional points and 37 ordinary ones. There is a unique special section point α. Its fiber partition of H contains either an empty fiber on a block E or a three-point fiber on a block Q. The [incidence calculation](section-deficit-two.md) gives these counts and [faithfulness on S](noncyclic-sections.md) identifies the marked stabilizer with a subgroup of Aut(S) fixing α.

**The marked stabilizer has order at most two.** This holds for every 13-point section with twelve avoiding directions, in either fiber type. For any puncture of the fourteen archived one-factorizations the marked stabilizer is trivial, for every labelling of the section and every choice of exterior pencils.

## Fixed points and fixed trisecants

Let g have order three in the physical stabilizer of S. Faithfulness gives order three on S. Its fixed set is closed under the Steiner product, since the third point on a pair of fixed points is fixed. A proper closed set F with more than one point has odd size. The other points of F form pairs about any point of F. Also |F| ≤ 6. For a point x outside F, each f in F determines a distinct third point on xf, outside F and different from x. Hence 13−|F|−1 ≥ |F|. The number of fixed section points is 1 modulo 3. The only possibility is one, necessarily α.

The other section points form four orbits of three. Every invariant section triple is one of those orbits. There are 26 section triples, so the number of invariant triples is 2 modulo 3 and at most four. There are exactly two. Write B and C for their physical trisecants. Their triples in S are disjoint.

A fixed ordinary point must lie on both B and C. Its two incident section trisecants form an invariant two-element set, so g fixes each. The blocks intersect in at most one point. The 37 ordinary points form orbits of lengths one and three. Consequently precisely one ordinary point y is fixed, and it lies in B ∩ C. Each of B and C has three points outside S. Since one is y, an order-three action on these three points fixes them all. The blocks have no other point in common. Their remaining four exterior points are fixed, and they must be the four exceptional points. Each trisecant contains two of them.

In the empty-fiber case there are no fixed points in H. Indeed, the unique color of a pair of fixed H-points must be fixed, hence must be α. Three fixed H-points are impossible, since the fibers at α are pairs. The number of fixed H-points is a multiple of three because |H| = 12. The full 66-point design would therefore contain exactly six fixed points: α, y and the four exceptional points.

A block through two fixed points is invariant and contains three or six fixed points, since its size is six. No block can contain all six. Such a block would share at least two fixed points with each of the distinct blocks B and C. The fixed-point traces of the blocks through fixed pairs would consequently form an STS(6). This is impossible, since the remaining five points about any one point cannot be partitioned into pairs. Thus the empty-fiber type also excludes order three.

In the triple-fiber case, Q is invariant. Its two points outside S ∪ H are both fixed. At most one is exceptional by the incidence bound. Since there is only one fixed ordinary point, they must be y and an exceptional point. This pair already shares B or C, contradicting its common block Q.

## A parity restriction for involutions on an STS(13)

No involution of an STS(13) fixes exactly one point. If α were its unique fixed point, the six pairs exchanged by the involution would give the six lines through α. Each remaining triple chooses one point from each of three different pairs, and is exchanged with its complementary triple. Assign bits zero and one within each exchanged pair. For two distinct pairs, their four physical point pairs have to be covered once. In the quotient by the involution there are two diagonal classes, equal bits and unequal bits, so exactly one occurrence of unequal bits per unordered pair of pair labels. There are 15 such pairs. On the other hand, each orbit of triples contributes an even number of unequal-bit occurrences, since the three pairwise bit differences in a triple have even sum. This contradicts 15 being odd. The fixed set of an involution has odd size and, if proper, has at most six points. It cannot have size five, since its ten pairs would have to partition into triples of pairs. Thus every involution of an STS(13) fixes exactly three points.

## Other prime orders in the point stabilizer

Suppose a prime p ≥ 5 divides the marked group. An element of order p acts faithfully on the section and fixes α. Its proper fixed set has size one or three by the closed-set argument. Since p divides 13 minus this size, the only possibility is p = 5 with three fixed points. They form a section triple. The ten other points split into two five-cycles A and D.

At each fixed point, the other five incident triples pair the ten moved points in an invariant matching. Such a matching uses only edges between A and D. The translates of an edge inside a five-cycle would give degree two there. The three fixed points therefore account for fifteen different cross pairs. Exactly ten of the 25 cross pairs remain. The ten triples consisting solely of moved points use two cross pairs each when mixed, so five are mixed and five lie entirely within A or D. The five pure triples form one orbit inside the same five-cycle. They would use fifteen different internal pairs among five points, which have only ten. This excludes order five.

The marked group must now be a 2-group. An order-four section permutation would have an involutory square fixing exactly three points. That square moves ten points, which would have to occur in four-cycles of the original permutation. Also no Klein four-group acts faithfully on the section: Burnside's orbit count would be (13 + 3 + 3 + 3)/4, which is not an integer. A 2-group of order greater than two contains an element of order four or a Klein four-group. The claimed bound follows.

## Consequence for all section labellings on the archived punctures

Delete two vertices of any one of the fourteen archived fourteen-vertex one-factorizations. The other twelve vertices carry a properly edge-colored complete graph on H. Thirteen colors represent S and the six-edge color is the special α. An automorphism preserving S and H permutes the twelve vertices and the colors and preserves the color of each edge up to that permutation. An automorphism acting trivially on S is already excluded by the marked faithfulness theorem.

The table lists the possible group orders of this colored graph when permutations of the colors are allowed. The common order-thirteen translation gives seven orbits on the 91 unordered punctures for each literal table.

| Group order | Table and puncture-orbit representatives | Labelled table and puncture inputs |
| ---: | ---: | ---: |
| 1 | 88 | 1,144 |
| 2 | 6 | 78 |
| 3 | 3 | 39 |
| 12 | 1 | 13 |

Every order-two color permutation in these groups fixes exactly one color. Hence none can preserve any Steiner triple system on those colors. As the only possible nontrivial physical marked stabilizer would have order two, it follows that **all 1,274 labelled table-and-puncture inputs force trivial marked stabilizer for every possible section labelling and at every occupancy of E.** The 1,144 inputs with trivial colored graph group have this property before the section triples are specified. Existence of the complete direction design or the 133-point geometry remains open.

## Reproduction

The verifier pins the [original factorization tables](https://github.com/tharunekam/math-work/blob/909f417a7e53043f76c8f08f9c14f1544fb448f1/research/math-fleet/workers/w247/mo460505/disjoint-plane-walks/split-arc-construction/prime-factorizations/thirteen.json), verifies the translation on each factor, and tries every image for each surviving vertex consistent with the colors already forced by mapped edges. It rejects a partial map only for a color collision or disagreement on incident colors. At each completed bijection it checks all 66 edges. It checks group closure and counts the fixed colors of every involution. The raw output lists each exceptional representative by least starter, puncture vertices, group order and number of involutions.

```sh
python3 -I puncture_automorphisms.py thirteen.json
```
