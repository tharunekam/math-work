# Independent review of the loss-counting integration

This review concerns the exact source bytes pushed at
`1455c18fbbbcf2e775c0d4b05ecd2b21c9652201`. It is a mathematical and source
review by the integrating agent, independent of the authors of the three
modules below. It does not replace kernel verification. The complete pinned
checker for these bytes was still running when this review was written.

| Source | SHA-256 |
| --- | --- |
| C4OrientedBudget.lean | 1e8597c2df88f25fff15b2bafd976f080957e83fded8c063b05873115e48e0d5 |
| C4MixedGainCounting.lean | 5a4bc6794787045c25b0e04abe57710948c036003da2746427468a4f86a71e3e |
| C4LossOrientationCounting.lean | d80ef6e23f9d9dd2e6829d14a525949c9a08d1c5ee454918eed885b65453b81c |

## Exact graph capacity

The orientation module counts darts of the actual finite simple graph. For
each actual edge, Mathlib's fiber theorem supplies precisely two darts.
Summing these fibers gives exactly twice the cardinality of an edge family
F. The hypothesis that every loss dart avoids F makes the two families
disjoint; their union is a subset of all graph darts. This proves
`2*|F|+|D| <= 2*|E|` without assuming any counting bound. The ordered-pair
version uses an explicit injective map into darts and preserves cardinality.

## Mixed vertices to gains

For each counted q, the hypotheses specify a positive root v, a zero-private
root u, and an eligible two-root replacement. Since v is positive and u is
not, they are distinct. The exact swap membership theorem therefore places
u in the actual gain set for the v swap. The pair {u,v} has at most one
common neighbor by C4-freeness. A two-level finite union covers every q;
overlapping fibers are harmless because the proof uses an upper bound for
the union. Primary private optimality is needed only in the second step,
which bounds each gain count by its corresponding actual loss count.

## Actual losses to oriented edges

The loss definition itself places every lost root in the old positive set.
For each source root, the target projection is an explicit bijection from
the corresponding ordered-pair fiber to its loss set. Summing the fibers
therefore counts every ordered loss once. There is no approximation here.

The singleton-loss theorem says that the lost root's old private fiber is
one vertex adjacent to the swapping representative. Its selected private
representative belongs to that singleton, so every loss pair is a genuine
edge of the representative graph. The final theorem applies the independent
orientation capacity bound to this exact relation. Its edge-avoidance
hypothesis is explicit; a later theorem must prove that hypothesis for the
actual far positive two-support vertices.

## Scope and remaining obligations

These modules neither bound zero-private supported vertices nor control
mixed supports of size at least three. They supply the components of the
restricted weighted two-support inequality. They do not prove the original
Ramsey exponent improvement, and the root file retains one placeholder.

The earlier swap-independence elaboration failure was caused by shadowed
membership names, not a new graph assumption. The corrected proof uses
distinct names for the two erase-membership facts; its statement and guard
are unchanged. Attempt 12 preserves the original failure. Successful
checking must be recorded against the corrected commit and exact source
hashes rather than attributed to the earlier failed packet.
