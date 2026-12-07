# A realizable five-section marking has trivial automorphism group

For the common cyclic-five construction in the [pencil model](README.md), a valid marked support consists of a simple 2-(13,6,5) design together with one heavy triple on each six-set. The 26 heavy triples form a Steiner triple system. **Any marked support admitting the required field labels has trivial automorphism group.** An automorphism in this statement need only preserve the supports and their distinguished triples. It may move or destroy a labeling.

A nonidentity prime-order automorphism of the marking induces a permutation of the thirteen points and preserves the marked triple system. The fixed-set and fixed-heavy-triple arguments in the [partition stabilizer proof](partition-stabilizer.md) exclude orders two, five, seven and eleven already on the marking. The [32 direct cyclic calculations](cyclic13.json) exclude thirteen. For completeness, there are 22 translation orbits on unordered triples in thirteen residues. Four unordered pairs of those orbits cover every cyclic distance once, and all four pairs are unit multiples of the two standard base triples. This can be reproduced by [enumerating the 22 triple orbits](cyclic-triple-systems.mjs).

For order three, Petteri Kaski's complete classification of 2-(13,6,5) designs lists 19,072,802 isomorphism classes, including 9,450 with nontrivial automorphisms. Exactly 1,717 classes have automorphism-group order divisible by three. The [classification and listed GAP data](https://users.ics.aalto.fi/pkaski/misc-2des.html) give the six-sets and generators of their full groups.

| Full group order | Coarse designs | Designs admitting an invariant marking | Invariant markings for one subgroup representative | Markings passing the individual-coordinate screen |
| ---: | ---: | ---: | ---: | ---: |
| 3 | 1,651 | 1,389 | 1,208,544 | 26,918 |
| 6 | 53 | 28 | 24,890 | 558 |
| 12 | 10 | 7 | 6,197 | 150 |
| 39 | 2 | 2 | 1,587 | 39 |
| 156 | 1 | 1 | 1,012 | 88 |
| **Total** | **1,717** | **1,427** | **1,242,230** | **27,753** |

Every one of the 1,717 computed point groups has one conjugacy class of order-three subgroups. For a chosen generator, enumerate its orbits on triples and on six-point supports. Assigning one heavy orbit to a compatible support orbit covers every pair in the selected triples. A choice using the same physical pair twice is discarded; otherwise an exact-cover column records each pair orbit. Support-orbit capacities allow repeated copies in the generic checker. The search enforces every pair exactly once and restores every capacity on backtracking. This enumerates all invariant markings for the chosen subgroup. Counts are labelled within the fixed representative design, without quotienting a second time by its centralizer.

For each marking the 78 homogeneous equations are the sums of the five relative differences at the 78 pairs of groups. The following table gives the nullity across every marking.

| Dimension over the five-element field | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Markings | 823,209 | 354,079 | 45,051 | 18,908 | 961 | 19 | 3 |

With one fixed point on thirteen groups, the order-three generator acts freely on the pair-equation coordinates and on the 78 light positions. The cyclic coordinate orbits split the matrix into a $26\times26$ evaluation at 1 over $\mathbb F_5$ and a $26\times26$ evaluation at a primitive cube root over $\mathbb F_{25}$. The quadratic factor is $X^2+X+1$. Total nullity is the first nullity plus twice the second. If a given coordinate vanishes on both kernels, every labeling gives that light position the forbidden value zero. In cases where the permutation does not act freely on pairs the checker uses the full matrix directly. The lightweight screen imposes no invariance assumption on the labels.

For each of the 27,753 surviving markings the full field solver tests every remaining distinctness constraint, using scalar normalization and exact backtracking on its nullspace. None admits a labeling. Thus an abstract order-three symmetry cannot occur even on the marked incidence data. The other prime exclusions prove the stated rigidity result.

A second run used the ordinary $78\times78$ matrix on all 33,686 markings in the 66 designs of full group orders 6, 12, 39 and 156. Every kernel dimension and final verdict matched the extension-field run.

## Reproduction

Download Kaski's group-order files `d1365ao3.txt`, `d1365ao6.txt`, `d1365ao12.txt`, `d1365ao39.txt`, and `d1365ao156.txt` from the linked classification. Run `node catalogue.mjs d1365ao3.txt 3` and the corresponding command for each other group order. Each output line records the primary catalogue ID, subgroup representative, number of invariant markings, kernel dimensions and full-solver calls. Passing first and last IDs restricts a shard, and a final `plain` argument runs the full matrix reduction on every marking. For example, `node catalogue.mjs d1365ao156.txt 3 1 1 plain` checks the most symmetric design without the extension-field screen.

The [compact receipt](catalogue-counts.json) stores the nine integer counts for each primary record in index order. For the separate order-thirteen obstruction, [32 explicit field certificates](cyclic13-certificates.json) give a linear combination of the 78 pair-sum equations equalling a forbidden zero light coordinate or a forbidden equality of two differences. Run `node verify-cyclic-certificates.mjs` to check every coefficient directly.
