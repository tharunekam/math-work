# Mixed signed terminal comparison through 84

Let g(r) count matrices of word length r in the original signed modular Cayley graph and D be its diameter. For every n≥4, if the last sphere contains a matrix whose central negative is absent and g(D)≤84, then g(D−1)≥g(D). A split contributes one signed terminal matrix and a paired projective site contributes two. The earlier theorem covers sizes through 80. The known parity and finite proofs leave sizes 82 and 84 at n≥1341. At even n the sign of the action on the three nonzero vectors modulo two makes the graph bipartite; multiplication by any generator injects the last sphere into its predecessor. We may take n odd.

Suppose the last comparison fails at size m. The union of its last two signed spheres has fewer than 2m matrices. Opposite splits have projective right distance at least 53 since a shorter distance forces 348 predecessors. The right distance between any split and the left rotation of any split is at least 34. We use only these earlier distance bounds.

### Opposite components

Take a shortest chain in the right two-step center graph between the opposite sets of splits if they belong to the same component. Only its endpoints are split. Write L for the sum of the right distances (one or two) along the chain. Then L≥53. Nonconsecutive closed stars are disjoint. Consecutive stars share two positions at distance one and one position at distance two, since there are no projective triangles or squares at these levels. The union has at least 4+ceil(3L/2) projected positions. By the exact split-star lemma at most two signs per endpoint are missing. The chain supplies at least 4+2ceil(3L/2) signed positions.

For each endpoint take its first h centers including itself, where h=max(0,1+floor((65−L)/4)). These two subchains are disjoint. Each such center x is within 2(h−1) of a split. Its left rotation stays at least 34−2(h−1) from both split endpoints. If that image lay in the right star of some chain center, the chain length via that center would be at least 2(34−2(h−1)−1)>L. The 2h left rotations are distinct, lie outside the right union and provide both signs. The total lower bound 4+2ceil(3L/2)+4h has minimum **178**, at L=54. For L≥100 the right union alone is larger. A failing terminal of size 82 or 84 therefore has two separate reflected cusp components.

The census of principal systoles through 58 has no odd modulus n≥1341 with a systole below 52. All 43 length-50 exceptions are even. The folded-component inequality consequently gives at least 78 projective right positions in a folded component. A folded pure component and the two distinct cusps contribute at least 156+6+6=168 signed positions. The lower bound of six for each cusp follows from a single split star. A folded cusp has at most two splits; only their right stars can lose signs, at most four altogether. Its reflection is another folded cusp, so this case also exceeds the budget. All subsequent component charts may be lifted integrally.

### Refined partitions and individually fixed components

The complete signed split-star profile records the actual projective height on the inward shear, outward shear and rotation sides of every split. The isolated-star gain is built into the profile.

| Signed total | Splits | Partitions | Initially deficient | Below after fixed parity | Residual |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 82 | 2 | 117,862 | 101 | 82 | 28 |
| 82 | 4 | 97,446 | 46 | 31 | 0 |
| 84 | 2 | 142,029 | 118 | 95 | 15 |
| 84 | 4 | 117,862 | 62 | 49 | 6 |

Here j is the number of paired centers in each cusp. In the baseline fixed-rotation deduction, a left split rotation cannot return to a cusp: such a cusp's chain would have to reach within one of a point at least 34 from its splits, already exceeding half the budget. If it enters an individually fixed pure neighborhood, reflection gives two pure centers at least 51 apart and at least 162 pure signed positions, in addition to the cusps. Thus when all pure components are fixed the two signs of each split rotation are new.

For j>0 include a nearby paired site from each cusp within two of a split. A return to a cusp is again too far. A hit in a fixed pure neighborhood forces two pure centers at least 47 apart; their chain supplies at least 150 signed positions and each nonisolated cusp at least 11 more. Hence these left marks give 2s+4 positions for s splits. This suffices for every residual with nonempty individually fixed pure parts. When no pure part remains, take the first two paired centers along a two-step spanning tree from the split set in each cusp. They are within four of a split. Their left rotations cannot return to either cusp, since the cusp budget bounds the radius by 26 even with two splits. The four paired marks across both sides, together with the split rotations, suffice for deficits 10 and 12.

The isolated residuals have two single splits and one pure component of size 40 or 41. At size 41 no exposed reflected pure shape exists through right size 75; its true right size is at least 76. The two six-position cusps and their two signed left rotations on each side give the required 168. At size 40, right size at least 74 similarly suffices. At smaller cost the full reflected census has eight exposed shapes, all of right size 72. Their center diameters are 17 or 25. None admits a rotation with at most seven exceptions from its own right neighborhood. The rotated pure set is reflection-invariant and therefore cannot enter either isolated cusp star: hitting one would force it to hit both, at mutual distance at least 51. Nor can one of its elements coincide with a left rotation of a split, since the original center sets are disjoint. Thus at least eight distinct pure left rotations escape the right pure neighborhood and both cusp stars. This pays more than the remaining deficit.

### Exchanged pure components

In every remaining partition the unpaid deficit is at most four. An increase in cost of either exchanged target increases the signed total across the reflected pair by four. A left rotation escaping on one side and its distinct reflected counterpart likewise give four. Therefore one need only test extremal right sizes of the repeated pure part q. Individually fixed actions are covered by the preceding argument. There is at most one exchanged pair in each listed multiset.

For the largest permissible per-cusp signed cost C, a center's distance to the nearest split is at most R=floor((C−6)/3) in a one-split cusp, or conservatively floor((C−4)/3) with two split sites. These inequalities follow from the right-star chain count and at most two missing signs per split. If 2R+1<34, left rotation cannot return to either cusp. If 2R+2 max(qᵢ)<53, reflection also prevents a hit in a fixed pure neighborhood or the use of both members of the exchanged pair by the same side. Thus every source mark on that side must fit into one exchanged target.

The remaining large-radius rows have just two equal pure parts and more source marks than target positions. Starting with a split whose rotation lies in the target U, propagate along a two-step spanning tree. For two adjacent splits their rotations must begin in the same target by the opposite-distance bound and reflection. A new source is within two of an already accounted center; it is within diam(U)+2 of the initial split. The inequalities diam(U)+3+R<34 and 2diam(U)+2<53 exclude return to either cusp or a change of target. The conservative diam(U)≤2q suffices in every such row. The capacity contradiction forces an escape.

For the remaining rows enumerate the actual one-split or adjacent-split markings in each extremal right neighborhood. Use the physical signed right score, including the outward shear at every split. Require a length-three predecessor witness at every paired source. There are 18 distinct target types across the two populations. Only five types have an affordable exposed marking.

| Splits | Paired per cusp | Exchanged part size | Closed target size | Maximum cusp cost | Exposed markings |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 4 | 16 | 30 | 21 | 72 |
| 2 | 6 | 14 | 27 | 27 | 212 |
| 2 | 6 | 6 | 12 | 27 | 6 |
| 2 | 7 | 13 | 25 | 31 | 80 |
| 2 | 10 | 10 | 20 | 41 | 11 |

For all 381 markings the data exhibit a left translation of a paired source whose two signs were not both counted. Normalize the split to the identity: T commutes with the split, so the required left translations really are T or T⁻¹ in these coordinates. Each witness is within three of the split. The exchanged target containing the split's left rotation stays at distance at least 34−diam(U) from every split, and the same holds for its mate. A fixed pure target hit by such a witness would contain two points too far apart by opposite distance and reflection. Both claims are checked using the actual shape and partition margins. The opposite cusp is too far away and no new local congruence can identify these witnesses with a previously counted right position. The signed cost on each side exceeds its allowed C. Six markings recur at size 84 with a different fixed part; their literal witnesses still satisfy the stricter distance bounds. This exhausts the original terminal comparisons claimed here.

Run `node verify-mixed-terminal-through-84.mjs`, or append `--replay` to regenerate the height tables, reflected shapes, transfers and all 381 literal witnesses.
