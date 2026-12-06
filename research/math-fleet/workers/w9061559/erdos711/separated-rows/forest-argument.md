# A sufficient condition using distinct subset sums

Suppose the positive directions other than the largest `M` have distinct subset sums. Equivalently, they admit no nonzero signed relation with coefficients in `{−1,0,1}`. If `s` is the second-largest direction, the sharp uniform width is again `max(M,2s)`. This note gives a mathematical proof of that extension. The Lean development in `SeparatedRows.lean` proves the modular specialization and its binary family.

Fix any window of the stated width. Reserve any multiple `x` of `M`. For every smaller direction `d`, select two consecutive multiples in the window. Form an undirected graph with one edge per direction and the selected pair as its endpoints. Distinct directions have distinct positive edge lengths. A simple cycle would traverse distinct edges and give a relation by adding their signed lengths around the cycle. Each participating coefficient is `1` or `−1`. Distinct subset sums rule this out, so the graph is a forest.

Root the component containing `x` at `x` when it belongs to the graph. Choose any vertex as root of each remaining component. Assign every edge its endpoint farther from the root. Every nonroot vertex occurs once, every chosen endpoint is a multiple of its edge direction, and `x` is available for `M`. The shared-multiple construction in the README supplies the matching lower bound.

For instance the smaller directions `4,7,9` have distinct subset sums and any pair of them has gcd `1`. No ordering of these three supplies a divisibility test for the first direction. The forest argument gives width `18` for `4,7,9,11`, independently checked over every translate modulo `2772`.
