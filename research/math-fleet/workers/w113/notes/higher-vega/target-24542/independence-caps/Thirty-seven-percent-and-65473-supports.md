# The 37/100 independence range and its consequence for 65,473 original supports

Every real probability weighting on original mask 24542 with maximum independent-set weight at most **37/100** has a half of unordered edge mass at most **1/50**. Within each of its three formerly outstanding price regions, the same range satisfies the stricter bound **99,999/5,000,000**. Each of the three closed caps is partitioned by two exact homogeneous cuts into three pieces.

| Original region | Pieces | Cap-generator incidences | Greedy orders | Integer mixed entries |
|---|---:|---:|---:|---:|
| 7 | 3 | 12,727 | 45 | 27,525,686 |
| 85 | 3 | 14,391 | 42 | 35,661,097 |
| 87 | 3 | 12,738 | 41 | 28,598,442 |
| Total | 9 | 39,856 | 128 | 91,785,225 |

The [certificate](cap-37-100.json) gives each cut, both children, every twelve-site greedy order and its positive integer ticket count. The proof is the physical interpolation argument from the [7/19 theorem](A-complete-independence-range-on-24542.md). In a weighted average of feasible physical halves, at least one outcome costs no more than the average. Here the 1/50 inequality holds on each piece because every mixed coefficient satisfies the common stronger bound. The original 91-region theorem and the earlier elementary price reductions apply elsewhere. Run `python3 replay.py cap-37-100.json` to reconstruct both sides of every cut from the original inequalities and verify the integer coefficients.

## Transfer to the original sixteen-site graph

Among all 65,536 physical support masks of the sixteen-site Vega graph, 65,473 now admit the 1/50 conclusion throughout the range α≤37/100. Here α is the maximum weight of an independent set for a probability weighting, and the mask specifies the sites of positive weight. The [earlier unrestricted domains](../../bispo-domains/Additional-Bispo-domains.md) account for 65,428 masks without an independence restriction. Of the 108 supports outside those domains, the [original homomorphism-order computation](../../residual-homomorphism-order/Residual-homomorphism-order.md) gives maps from 20 supports onto mask 22526 and from 25 further supports onto mask 24542. These groups are disjoint. On the 20 mapping to 22526, the [stronger original cap theorem](../../target-22526/Five-randomized-generator-cap.md) extends through 7/18. The 63 other masks lie outside this counting argument.

For such a homomorphism f, push the source weights forward by summing them over colour classes. The preimage of an independent target set is independent, so the largest independent-set mass of the pushforward is at most that of the source. A target half pulls back by using the same chosen fraction throughout each positive colour class. Both total mass and coordinate bounds are preserved. Since source edges occur only over target edges, their unordered edge mass is bounded by that of the target half. The same argument applies to any finite graph mapping to one of these support graphs. For a uniform finite graph, the vertex rounding in the [7/19 theorem](A-complete-independence-range-on-24542.md) gives an actual set of exactly ⌊n/2⌋ vertices spanning at most n²/50 edges.

Run `python3 verify-residual-domains.py` for the independent count. It reconstructs inclusion in the earlier 41 maximal domains for all 65,536 masks, checks the exact identity of the 108 remaining masks against both earlier certificates, decodes the 45 explicit positive maps and checks all 41 original edges wherever their endpoints are occupied. The [coverage table](independence-support-coverage.json) lists the two sets of mask integers and every mask outside the cover.
