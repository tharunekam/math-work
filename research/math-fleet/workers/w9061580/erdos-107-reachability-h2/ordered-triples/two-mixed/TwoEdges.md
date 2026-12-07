# Two mixed edges suffice with arbitrary triple signs

Give each increasing triple of fifteen ordered labels a positive or negative sign. A monochromatic chain has that sign on every consecutive triple. Assume that positive five-chains and negative six-chains are forbidden, as are common-endpoint pairs of a positive four-chain and a negative four-chain, or a positive triple and a negative five-chain.

The graph has an increasing pair of labels at each vertex. Its sources are the final pairs of negative five-chains. Its destinations are the final pairs of positive four-chains. It has two edge rules.

1. When a positive triple and a negative triple have the same first label, draw an edge from the final pair of the positive triple to the final pair of the negative triple.
2. Draw an edge from any pair beginning at a label to the final pair of any negative four-chain beginning at that label.

Under the four stated conditions some source reaches a destination in zero, one or two edges. This conclusion holds for arbitrary signs, with no prescribed central quartet and no sign-change condition on quadruples. Both constants are sharp. On fourteen labels the example in [FourteenLabels.md](../../mixed-two-step/FourteenLabels.md) has no path even when an additional edge rule is available. At fifteen labels the table with adjacent word 549 in [the census](../fifteen.json) requires exactly two edges.

## Finite proof

The 13 adjacent triple signs admit 1,712 words after forbidding runs of three positive signs and four negative signs. The 1,902-variable, 12,599-clause formula tests whether a table with a fixed word can avoid a path of length at most two. Length-four and negative length-five chain flags enforce the four conditions. All seed pairs belong to stage zero. Each mixed edge forces reachability at the next stage. Positive four-chain terminal pairs must be absent at stages zero, one and two. The auxiliary flag for a shared label factors the implications through that label. Any table with no short path extends to these clauses by using its actual chain flags and its actual reachable sets at each exact depth. Conversely, traversal from a forced seed along a genuine edge forces every destination reached this way into the indicated stage.

Every case produced a contradiction. The independent reverse unit propagation checker verified 1,910,706 conflicts with 824,294,313 propagations. The search used 2,543,565 branch decisions. Run `node verify.mjs` to regenerate and independently check every proof trace. Optional zero-based start and exclusive end arguments select a range of words.

Run `node witness-distances.mjs` for a direct graph check on the 873 feasible representatives from the fifteen-label census. The selected witness tables have minimum distances zero, one and two in 637, 173 and 63 cases, respectively. These counts describe the supplied tables. The upper bound of two covers every table by the exhaustive proof above.
