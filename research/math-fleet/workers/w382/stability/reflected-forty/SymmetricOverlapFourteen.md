# A 41-point counterexample must meet the symmetric witness in 14 to 29 places

Let W be the 40-element symmetric progression-free subset of {1,…,90} listed in outside28-complete.json. Every 41-element subset A with no four-term arithmetic progression must satisfy

    14 ≤ |A ∩ W| ≤ 29.

The earlier [symmetric-witness census](https://github.com/tharunekam/math-work/blob/e3a28f596524beea25d5db6b7c85b6bfb93ea5a7/research/math-fleet/workers/w382/stability/reflected-forty/SymmetricWitnessNeighbors.md) proved the upper bound and eliminated all cases with at least 29 members of A outside W. This examination eliminates the next case, exactly 28 outside and 13 inside.

Write C for the 50 integers outside W. Selecting 28 of C means deleting 22. Every four-term progression entirely in C needs a deleted member. The search branches on deleting or retaining one site of an uncovered progression. A progression with only one undecided site forces its deletion. Disjoint uncovered progressions give a lower bound on the number of remaining deletions. Once all such progressions are covered, the algorithm enumerates every way to finish its deletion budget.

For a site w in W, every progression with w and three sites of C requires one of the three to be deleted if w is selected. A disjoint collection of these triples bounds the additional deletions needed for w. Three permanently retained sites in a triple rule out w. Pruning when fewer than 13 sites of W remain possible therefore preserves every admissible selection. At each surviving leaf, all single-W constraints are checked, then a second backtracking search tests every eligible inside choice against all progressions with multiple sites of W.

The 15 runs partition the deletions by their first three or six bits in the increasing list C. Seven runs use a nonzero three-bit pattern. The remaining eight use the three high choices beyond a zero three-bit prefix. Together the searches visited **205,559,441** branching nodes, reached **176,102,883** complete outside selections after pruning, and made **13,368,726** calls in the inside completion search. The number of 41-point solutions was zero. The bound concerns intersection with the one specified W and leaves the unrestricted extremum open.

Run `node verify-symmetric-outside28.mjs` to check the physical witness, full partition, and all 15 exhaustive counts. An integer argument from 0 through 14 replays one partition independently. The data file preserves every count and the full witness.
