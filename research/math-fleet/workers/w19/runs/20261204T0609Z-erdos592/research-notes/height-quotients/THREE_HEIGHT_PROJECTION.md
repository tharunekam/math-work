# Projecting the four-level countergraph to height three

The two projections below change different parts of the published W4 construction. Their failures concern the concrete graph and the two specified trace profiles.

## Keep the graph and recode the input

`W19TernaryGapProjection.arc_uses` proves, on the actual `W19FirstRunGraph.Arc` automaton, that a directed edge uses proper gaps with all three heights 2, 3, 4 on its source and a proper gap of height 1 on its target. Proper means the owner has already emitted a leaf. Thus every first-leaf dummy may be arbitrary. The finite transition invariant certifies every accepted word length, including the finite cutoffs used to define edges between infinite streams.

If each vertex emits at most three of the four proper height codes, every source and target have different colors according to whether that vertex ever emits a proper height-1 gap. This remains true if each vertex chooses its own omitted height. The resulting graph is bipartite. Principal vertex partition gives a full independent suborder at every omega power, including the open carrier of type ω^(ω³).

`W19ClockGapProjection.full` permits the word to choose a different ternary codebook for each color of a finite coloring of ordered pairs of physical numerical leaf positions. The word may use any earlier leaf to select the color of the current emission. An infinite pair-homogeneous set of clock values exists. A strictly increasing height-three word embedding places all numerical leaves in that set, so one ternary codebook suffices for each word on the resulting full subcopy. This endpoint uses absolute physical leaf numbers. The generic `full_of_support` accepts a different serialization given order-preserving embeddings into every infinite numerical reservoir.

`W19CumulativeGapProjection.full` gives the corresponding endpoint for cumulative raw leaf increments, for the kernel-checked source hash in the manifest. From a seed equal to the outer arity, the next physical clock is previous + 1 + increment. The verified strictly increasing re-encoding at every finite nesting depth sets the next clock to f(previous + 1 + source increment). Subtracting previous+1 recovers a legal raw increment. Every arity is preserved, so the root seed equals the new outer arity. The `coords_timeline` identity checks the correspondence with the four-level model's actual numerical serialization.

These exclusions leave recoders that use the nested prefix, an unbounded structural statistic, or a pair-dependent choice outside the finite shared clock coloring. No theorem here asserts that every three-level countergraph must use this recipe.

## Recode the target profile

For each of the 81 functions from the four original heights to three output heights, the certificate contains three concrete streams inducing the quotient of 23432/1111 on all three pairs. The stand-alone checker reconstructs ordinary three-level leaf trees, sets strictly increasing keys by padding empty outer blocks, emits points by the cumulative clock rule, and computes each LCA from the first unequal entry of two actual tree paths. It retains the first leaf of every noninitial owner run and checks all nine adjacent heights separately on each pair. The witnesses have between 20 and 31 physical points in total. Thus collapsing the targets while allowing ternary physical trees loses triangle-freeness for every such map, including the three monotone surjections.

The 81 finite examples are executable certificates. The input-recoding exclusion and the ordinal independent-set conclusions have separate Lean receipts. Reproduce the finite test with `python research592/source-scout/check_three_height_quotients.py`. No unrestricted Erdős 592 statement is proved here.
