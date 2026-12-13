# W160: exact greedy chains of convex deficit regions

Continuation of PR #813, using the original W160 catalogue, graph and rounding constructions; preserve all original attribution. Not a registered-root proof or a new whole-cell certificate.

## Mathematical theorem

Let a finite family of closed convex regions intersect a segment parametrized by s in [0,1]. Each intersection is an empty set or closed interval. Starting at r=0, among regions containing r take the largest right endpoint r' of their intersections. If none extends strictly beyond r, stop; otherwise replace r by r'. This procedure reaches 1 if and only if the entire segment lies in the union (assuming 0 is covered). Indeed each step covers [r,r']; any interval used for a strict extension cannot extend again, so there are at most as many steps as intervals. If r<1 and no interval extends from r, all intervals meeting (r,1] start strictly after r or are absent: finiteness gives a positive uncovered gap. This proves necessity as well as sufficiency. Unlike the two-region method, intermediate regions need not contain either original endpoint.

For a region containing a known rational r, its exact right endpoint is calculated by the supporting-cut algorithm of EXACT-SEGMENTS.md, with r replacing 0 as the feasible anchor. A failing upper endpoint s has a positive-part sign set whose affine bound exceeds threshold at s but is at most threshold at r. Thus the bound has positive slope and supplies a strictly smaller rational upper bound still at least r. No failing sign set recurs, and coordinate signs can change only once during monotone descent (zero ties included). This terminates and returns the exact right endpoint. To test all regions at r, first bound each capacity above by the maximum of its values at the adjacent 1/256 grid endpoints. The resulting deficit is a lower bound, so rejecting a region with that lower bound above threshold is safe. Every surviving candidate is checked by exact BigInt rational arithmetic before it can extend the chain. All grid numerator products and sums fit the verified safe-integer bound 2*256*B^3; losses are at most the scaled total reference mass. Threshold multiplication and rational cuts use BigInt.

## Computation

The earlier 5305 two-endpoint-region segments were reproduced. Among the remaining pairs, select those whose maximal endpoint-active grid exit lengths sum to at least 224 out of 256. This selects 1232 previously uncovered segments. Greedy exact search certifies 440 of them (438 chains with three regions, 2 with four); 792 stall. In particular 6 of the 17 previous grid-sum-255 misses are now covered. The new total lower bound is 5745 of 137026 distinct-center segments. This is not an exhaustive arbitrary-chain census outside the selected band.

Executed using pinned ResidualPairs.lean blob 37fe5529810407acac306edff43554329c0faf57 and separate-deficits.json blob dda0761a74d5029a40fbfbc0f4470223a3513fcd. Source at cfd57e66b7dee7dab75d15f1b96165cbe64479fe, certificate at 1df9c4530d93f03b53e209eee3db306a04f09983. Immutable readbacks: source blob 2b014dcd7a3553871468b1a53bd86d3687ebffd2; certificate blob ac4a81b58b3bc1aedef86854ceb9ac07fd8dc70c. A separately implemented direct BigInt rational verifier checked both endpoints of all 1322 constituent intervals (2644 inequalities), usability, continuity, strict advance, uniqueness and final endpoint 1 against those readbacks; zero failures. This verifies the positive witnesses, not an independent exhaustive check of the stalls.

Replay: node verify-chain-segments.mjs ResidualPairs.lean separate-deficits.json 224 chain-witnesses.json

## Previous native receipt

Run 49087769731, job 150997146188, completed successfully on the prior exact-segment head. The actual job log reports 5305 covered, 15 exact additions, 32 near misses, 131721 uncovered, and all 17 declarations with exactly [propext, Classical.choice, Quot.sound]. New chain search awaits hosted reproduction and independent owner review. Whole-cell baseline remains 991/1006.
