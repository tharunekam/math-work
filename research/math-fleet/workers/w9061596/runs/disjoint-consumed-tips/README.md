# One-sided tail mass and disjoint consumed tips

In the fixed ternary balance search, an eventual first parent uses a nonempty subset of the currently exposed support tips. Different first parents cannot consume the same exposed prime under the single-use support condition. The numerical experiment enumerates feasible simultaneous attachments by the available ternary budget and disjoint consumed subsets, then uses a maximum over packs of at most three attachments. The cap is a replacement for the sum of individually largest attachment masses in the original replay.

At depth 3, fan 4, attachment window 8, and 80 bits, the unchanged baseline traversed 882,359 states. With the disjoint packing upper bound, the root traversal finishes with 685,540 states and 249,883 leaves, maximum depth 38. Its first-prime branch totals are 16,960, 668,367 and 212. Other files vary fan, depth, and window while retaining the original independent bound. All computations use exact integer arithmetic. Run node packing-upper.mjs 3 4 8 80 to reproduce the disjoint experiment.

These are numerical results. A formal upper-bound proof for all distinct first-parent attachments, and a stock-accepted direct certificate, remain outstanding.
