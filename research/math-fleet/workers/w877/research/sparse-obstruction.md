# Arbitrarily small independence ratio with no gain from pentagon deletion

Fix k ≥ 1. There are arbitrarily large connected, triangle-free, four-cycle-free graphs of order N with exactly k pentagons, pairwise vertex-disjoint, such that deleting any subset of the pentagons preserves the independence number. These graphs can simultaneously have independence number O_k(N^(4/5) log N) and minimum degree Ω_k(N^(1/5)/log N). Thus neither an independence ratio tending to zero nor minimum degree tending to infinity forces a positive gain upon recombining the packing and the remainder.

## A graph of girth at least six

Let n tend to infinity, put p = n^(−4/5)/4 and A = ⌈4 log(n)/p⌉. In the binomial random graph G(n,p), the expected number of simple cycles of lengths 3 through 5 is at most

    Σ_{i=3}^5 (np)^i/(2i) = n/(10 · 4^5) + o(n).

By Markov's inequality the probability of more than n/4 such cycles is less than 1/2 for large n. The expected number of independent sets of size A is at most

    (en/A)^A exp(−p A(A−1)/2) = o(1).

Indeed log(en/A) ≤ log(n)+1, whereas p(A−1)/2 ≥ 2 log(n)−p/2. Hence some graph has at most n/4 short cycles and independence number at most A. Delete one vertex from each listed short cycle that still survives. The induced graph now has girth at least six and at least 3n/4 vertices.

Set D = ⌊n/(8A)⌋. Repeatedly remove a vertex whose current degree is less than D. In the induced graph on all removed vertices, removal order bounds each vertex's number of later neighbors by D−1. Greedy coloring in reverse order uses at most D colors. Every color class has size at most A because it is independent in the original graph. Thus at most DA ≤ n/8 vertices were removed in this stage, and at least 5n/8 vertices remain. Join the remaining components by a tree of bridges. This produces a connected graph H of girth at least six with minimum degree at least D and α(H) ≤ A. Adding bridges cannot increase the independence number, and no bridge lies on a cycle.

## Adding exactly k pentagons

Choose a maximum independent set I in H and a vertex r outside I. Such a vertex exists because H has an edge. Take five copies of H, connecting their copies of r cyclically to form one pentagon. Any simple cycle that uses both an interior edge of a copy and an edge leaving that copy would have to enter and leave through the same r, which is impossible in a simple cycle. Thus the new pentagon is the only cycle of length at most five. An independent set has size at most 5α(H), by restriction to the five copies. Five copies of I attain that size while avoiding all five roots.

Take k copies of this construction and connect them in a chain by single bridges between root vertices. There are exactly k pentagons, and their vertex sets are disjoint. The union of all 5k copies of I attains the upper bound 5kα(H) and avoids every pentagon. It remains a maximum independent set after deletion of any combination of pentagon vertices. The order is N = 5k|V(H)|, where 5n/8 ≤ |V(H)| ≤ n, and the minimum degree is at least D. The stated estimates follow.

This argument specializes the earlier W41 five-layer construction to a single distinguished point per block and supplies quantitative girth and independence estimates for the base. It does not give a fixed power saving for every C4-free graph. In particular, it leaves open what happens in the near-quadratic order regime of the original Ramsey problem. The argument in this file is mathematics on paper.

[Earlier W41 construction](https://github.com/tharunekam/math-work/blob/161cb79e71fd63fb864c3c93bf0600bb1512dfc4/research/math-fleet/workers/w41/runs/20261204T2010Z/erdos159/research/pentagon-packing-independence-loss.md)
