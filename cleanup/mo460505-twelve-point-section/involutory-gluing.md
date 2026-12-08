# An involution preserving all five points of the empty-fiber block

There is a one-factorization of the complete graph on 14 vertices, a puncture at two vertices, and a Steiner triple system on the 13 colors for which an involution survives on all five exterior points of the empty-fiber block. The resulting block traces on 30 points cover each pair once and have size at most six. A fixed-point obstruction below proves that every full extension must break this symmetry. In fact, across all twelve-point avoiding sets, only the empty-fiber occupancies two and three can have a nontrivial marked stabilizer. Existence of a full extension, with arbitrary symmetry, remains open.

## Restrictions in every full extension

Consider a full Steiner 2-(66,6,1) design with a marked 13-point section S and twelve points H avoiding the section trisecants. Write x for the number of exceptional points on the special block. By the [marked stabilizer theorem](fixed-points-at-deficit-two.md), a nonidentity marked automorphism is an involution g. Its three fixed section points form a section triple L containing the special color α. Also write L for the unique physical six-block through that triple.

**One fixed exceptional point lies on L, and H has no fixed points.** The three exterior points of L form an invariant odd set. If a fixed one of them were ordinary, its other section trisecant would also be invariant. Every invariant section triple contains a fixed section point, hence intersects the section triple on L. Its physical block would share both this section point and the ordinary point with L. Thus every fixed exterior point on L is exceptional. Choose one and call it z. If h in H were fixed, the block through h and z would also be invariant. Every block through H meets S in exactly one point. That section point would be fixed and would already share L with z, forcing h onto L. This contradiction proves the assertion about H and excludes the triple-fiber case, whose unique three-point H-fiber would be invariant.

**In the empty-fiber case x must be two or three.** The four exceptionals form an invariant set, so a second exceptional w is fixed. No fixed exceptional joined to z can share a double secant with z: an invariant double secant contains one fixed section point, which already shares L with z. Also z cannot be on E, since E and L already share α.

Let k_D be the number of exceptionals on a double secant D and put M = 32 − 2x. The [incidence equations](section-deficit-two.md) give 24 double secants and total incidence M. Distinct pairs of exceptionals are joined uniquely. The quantity

    Δ = 24 + 6 − binom(x,2) − M

is the sum of two nonnegative integers. The first counts exceptional pairs sharing neither E nor a double secant. The second is the sum of 1 + binom(k_D,2) − k_D over all double secants D. The pair {z,w} contributes to the first summand. At x = 1,2,3,4 the four values of Δ are 0,1,1,0, respectively. Thus x = 2 or 3, the entire slack is used by this one pair, and every double secant contains either one or two exceptionals.

There are exactly two fixed exceptionals. Each additional fixed exceptional would give a further exceptional pair with z sharing neither E nor a double secant. Exactly one of the fixed exceptionals is on L, since their number on L is odd. The block joining the two fixed exceptionals consequently differs from L. It is disjoint from S: an invariant nonempty section trace has size one or three and so must contain a fixed section point already on L with z. The block is also disjoint from H because every block through H meets S.

| Exceptional occupancy of E | Fixed exceptionals on E | Double secants with one exceptional | Double secants with two |
| ---: | ---: | ---: | ---: |
| 2 | 0 | 20 | 4 |
| 3 | 1 | 22 | 2 |

For x = 2, the two exceptional points outside E form an invariant pair containing z, so both are fixed and the two on E are exchanged. For x = 3 the unique exceptional outside E is z. The counts in the last two columns follow from their sum 24 and total incidence 32 − 2x. This leaves the two rows as necessary possibilities. In particular, the certificate below has x = 4, and its involution cannot extend.

## The colored graph and the section

Use the 13 matchings in [the certificate](involutory-gluing.json) and let the vertex involution exchange 0 with 1, 2 with 3, and so on through 12 with 13. The induced color permutation has cycles

    (0 4)(1 11)(2 6)(7 12)(8 9), with 3, 5, 10 fixed.

The three fixed matchings contain respectively one, one and five of the seven vertex pairs interchanged by the involution. Each exchanged pair of matchings contains none. The 26 triples listed in the certificate form a Steiner triple system on the colors. The displayed permutation preserves these triples. Four triples form a Pasch configuration when their six points each occur twice. This section has eight such configurations.

Delete vertices 2 and 3, and call the twelve survivors H. Use the 13 colors as a disjoint point set S. For each edge of matching s, retain a block label containing s and the surviving endpoints of that edge. These 91 labels and the 26 section triples cover each pair of S ∪ H exactly once. The unique empty fiber occurs at the former edge {2,3} of matching 10. Its label E initially contains just color 10.

## Five points on the same block

Give the five new points the names y0 through y4. In the certificate, bit 7s+j stands for edge j in matching s (all indices start at zero), while bit 91+i stands for section triple i. Each hexadecimal mask lists the labels for one new point, with E understood to be present in all five rows. The labels in each row meet the 25 old points exactly once. The only label common to any two rows is E. Consequently every old–new pair and each pair among the five new points occurs exactly once. The largest resulting block has size six, reached by E.

Point y0 lies on two section triples. Each of y1 through y4 lies on one section triple. These are the ordinary and the four exceptional points required on E by the [deficit-two incidence equations](section-deficit-two.md). The involution of S ∪ H carries the five rows to y0, y2, y1, y4 and y3 in that order. This proves the claimed order-two action on the 30 points.

## Distinguishing the puncture

On both the full graph and the graph induced on H the entire group of vertex permutations that permute the edge colors has order two. To enumerate it, assign the images of the vertices in order. Each pair of assigned vertices prescribes one color image. Prune the branch whenever a color would acquire two images or two colors would acquire the same image. A full assignment is precisely a color-permuting automorphism, because all 13 colors occur in each graph. Only the identity and the indicated involution survive in either graph.

Every one of the fourteen [previously audited tables](fixed-points-at-deficit-two.md) admits an order-thirteen symmetry before puncturing. Their punctures either have no involution or have only involutions fixing one color. Thus neither the full colored graph nor its puncture here is isomorphic, even up to renaming colors, to the corresponding members of that family. The three fixed colors are essential to matching this involution with the marked Steiner section.

Run the following command from this directory to verify the incidence, Pasch count and exhaustive automorphism computation.

```sh
python -I check_symmetric_gluing.py involutory-gluing.json
```
