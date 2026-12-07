# The original signed terminal comparison through 67

Let g_D be the last nonempty sphere count for the original four marked generators of SL₂(ℤ/n). For every n≥4, g_(D−1)≥g_D whenever g_D≤67. The two new fully paired cases have 64 and 66 signed sites, or K=32 and K=33 projective sites. The mixed through-66 theorem already covers their split alternatives. The odd population 67 cannot occur at n≥1341: every split is paired under inversion with a *different* cyclic exponent, and the other projective sites have both central signs. For n≤1340 the original rank census through commit 473f463ec8f55a4445c71c567f55bd8317265246 covers the assertion directly.

For larger n the radius-22 bottom-row bound gives projective relative systole greater than 44. Two halfwords of at most 22 letters representing the same modular matrix have integrally equal bottom rows up to a common sign, because their coordinates are at most 631. Their quotient is then an integral translation with exponent divisible by n, whose marked length is the absolute value of the exponent. It must be the identity. A folded chordless center cycle consequently contributes at least ceil(3·45/2)=68 right neighbors, enough for both cases. The three-step exposure restriction, the involutive reflection and the two integral centered orientations are the ones proved in the through-55 and through-63 certificates. Write N(A) for the right closed neighborhood of a projected component.

| Projective population | Connected centered supports below target | Pass exposure | Integer partitions below target | Disconnected configurations after reflection |
|---:|---:|---:|---:|---:|
| 32 | 2,368,394 | 333,656 | 62 | 51 |
| 33 | 627,949 | 64,125 | 84 | 51 |

No exposed connected support retains simultaneous conjugates of S and T within its exterior budget. This check allows distinct integral lifts for possible modular incidences and uses the necessary projective trace conditions. The largest integral entry tested on a marked image is 181 at both populations. The connected calculation at K=32 includes 997,564 fixed-endpoint and 1,370,830 exchanged-endpoint connected representatives.

## Translation and inverse at two distant components

Let b=2K−1−Σ|N(C)| and R=4+2b. At distance greater than R, an image of a single two-step-connected component with at most b exterior positions can reach at most one of the two right neighborhoods. The ordinary local contradiction uses the larger A whenever its own neighborhood plus b has fewer than 2|A| sites and A cannot fit into the other neighborhood with b exceptions.

The remaining far cases use both registered translation directions. In a normalized chart, a conjugated T or T⁻¹ that sends A to N(A) with b exceptions must appear among anchored matrices of nonidentity projective class and trace ±2 modulo the modulus. If no such matrix exists, both T and T⁻¹ must send A toward the other component gB. After removing the common placement g, the two images have the form U and V, where each sends A to N(B) with b exceptions. A shortlist for either image comes from assigning each of b+1 distinct source anchors in turn to a point of N(B). The actual translation and inverse are distinct projectively. Further, the quotient U⁻¹V is conjugate to T² or T⁻² up to central sign. The two candidates therefore have to be distinct and their quotient trace must be ±2 modulo n. We test this necessary condition in either component as appropriate. It excludes all remaining far cases. The arguments use a common exterior budget for the two marks when invoking a local bound, and permit the whole budget for each individual approximate embedding.

When component sizes or their neighborhood sizes differ they are individually invariant. For equal size and equal neighborhood size the checker covers both possibilities: two individually invariant supports or an exchanged pair gδ(A). At K=32 two 16-site components can have equal right size 30 or 31, and the 31-site-neighborhood inventory alone includes 285 unrestricted shapes. Near placements are enumerated at distance 3 through R, using a common lifted reflection for individually fixed supports and the actual reflected partner for exchange.

| K | Shape pairs in the far check | Excluded by the larger component's own bound | Excluded by T and T⁻¹ | All near placements | Disjoint near placements | Allow both S and T |
|---:|---:|---:|---:|---:|---:|---:|
| 32 | 9,175 | 8,286 | 889 | 8,793,374 | 7,159,499 | 0 |
| 33 | 7,683 | 7,330 | 353 | 7,565,856 | 6,288,076 | 0 |

## Three individually fixed components

For three distinct pairs (component size, right size), each component must be fixed. All close placements of each pair are checked for a common reflection. If the largest is isolated, check whether it can embed in either small right neighborhood or in the union of two close small neighborhoods with b exceptions. If it is close to just one small component and the third is distant, the isolated small cannot receive the large image. Screen both large marked images against the two close neighborhoods. When all three are linked by close pairs, normalize one near placement, enumerate the other relative to either member of that pair, test the common reflection and all source images. If all components are far and neither small neighborhood can receive the large image, the one-component bound applies. These tests also apply to two equal small shapes when each is individually fixed.

Only the 16+10+6 configuration with right sizes 30,20,12 and b=1 retains a close common-reflection pair among the distinct cases. Four out of 8,488 disjoint pair tests survive. All four isolated-neighbor tests then fail the required simultaneous marks. No full reflected triple survives there.

## Two equal small components

Two six-point hexagons are checked by the established three-cluster procedure. The large populations/right sizes are 20/38, 20/39 and 21/40. They leave 4,362, 760 and 2,788 disjoint reflected triples, respectively; none supports both left marks.

The new equal small size is eight, with right size 16. There are two unrestricted exposed shapes up to translation and reflection and one individually invariant class. When the two are exchanged and the large component A is close to either, it is close to both by reflection. Place the first with respect to A in its centered chart and take the exact image under each lifted reflection of A to obtain its partner. If A is far from both, and the two smalls are also far, neither small neighborhood receives A even with its budget. If the smalls are close, enumerate each placement of B and δ(B) and test A against their combined right neighborhoods. In the only nontrivial row (16/30 with b=1) 46 placements of the first small shape and 24 of the second admit an approximate embedding of A. Neither left mark can land in A's own neighborhood. For both to cross would require two embeddings with relative trace ±1, while the opposite translations require distinct embeddings with relative trace ±2. The small unions fail both tests throughout.

| Large sites/right size | b | Disjoint exchanged triples, by small shape | Retain the left rotation |
|---|---:|---|---:|
| 16/30 | 1 | 774 and 774 | 0 |
| 16/31 | 0 | 222 and 222 | 0 |
| 17/32 | 1 | 830 and 830 | 0 |

## Two equal large components and an isolated small shape

For 13+13+6, both large right sizes are 25 and the small right size is 12. All four 13-site extremal shapes must be exchanged. For 16+16+1 with right sizes 30,30,4 it is also possible for the large shapes to be individually invariant. The checker recognizes the two individually invariant classes among the three unrestricted 16-site shapes. No close individually fixed large component shares a reflection with the singleton. In both rows b=1.

If the small component is far from both large ones, neither large shape can fit in its neighborhood with b exceptions. Therefore no marked image of a large component can meet that small neighborhood: all larger right neighborhoods form a cluster separated from it, whether or not the two large ones are themselves close. The large pair would have to live in its two right neighborhoods with at most one common exterior position. Their resulting capacities 51 and 61 are below twice the large-pair populations of 26 and 32. Apply the two-component 13+13 result from the through-55 proof, or the 16+16 two-component row above. Both arguments are for the actual component charts and arbitrary conjugates of the left marks, under the local exposure and reflection assumptions inherited from the full terminal set.

A small component close to an exchanged large one is close to both. Center the small component, place one large shape, and enumerate its partner by all possible lifted reflections of that centered small shape. Take b+1 distinct anchors from the full placed source union, including when the fixed small component is just one point. At 13+13+6 this yields 6,678 disjoint reflected triples and at 16+16+1 it yields 696. None even admits the left rotation at the permitted budget.

Run `node verify-reflected-terminal-through-66.cjs` to regenerate the complete paired ledger. The six types of argument above concern exactly the required last comparison at the new populations. They leave the unrestricted unimodality assertion open.
