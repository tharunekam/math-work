# How much a face can gain from individually addable edges

For a square-free $H\subseteq Q_n$, call a missing edge free when its addition alone preserves square-freeness. Write $U$ for their set. For $n\ge4$ one can retain every edge of $H$ and add at least $\lceil |U|/n\rceil$ edges from $U$. There are graphs with half the cube edges free for which every such extension adds at most $2|U|/n$. Thus the worst-case order of simultaneous addability is $1/n$ even when a positive fraction of all edges are individually addable.

## A matching meeting every square at most once

Two disjoint perfect matchings of $Q_4$, each meeting each square at most once, are listed below. Vertex labels are four-bit integers with bit zero the least significant.

| Matching | Edges |
| --- | --- |
| $A$ | $(0,1),\ (14,15),\ (5,7),\ (8,10),\ (2,6),\ (9,13),\ (3,11),\ (4,12)$ |
| $B$ | $(4,5),\ (10,11),\ (0,2),\ (13,15),\ (3,7),\ (8,12),\ (1,9),\ (6,14)$ |

Perpendicular edges of a matching cannot share a square. The two edges in each direction in either row have lower endpoints differing in more than one bit, so the parallel case also holds.

In $Q_n$, use $A$ or $B$ on each four-dimensional layer according to parity of the other $n-4$ bits. The layers are individually matched. A square with one layer direction and one external direction can contain two matching edges only if the two layers selected the same base edge, impossible by disjointness. A square using two external directions contains none. This produces a perfect matching $M$ meeting each square at most once. A uniform cube isometry sends any fixed edge into $M$ with probability $1/n$. For every isometric copy, the free edges it selects can all be added together, since each square gets at most one edge and each proposed addition is individually permitted. Averaging proves the claim, including the same bound $1/n$ on the fraction of total nonnegative weight of free edges that can be added.

## Exact dimensional restriction bound

Let $P_n$ be the maximum square-free edge density in $Q_n$. For any square-free $H\subseteq Q_n$, let $p(H)$ be its density and $t_s(H)$ the fraction of all cube edges missing with exactly $s$ three-edge detours. For $4\le m\le n$,
$$
 P_m-p(H)\ \ge\ \frac1m \sum_{s=0}^{n-1} t_s(H)
 \frac{\binom{n-1-s}{m-1}}{\binom{n-1}{m-1}} .
$$
Use the zero convention for binomial coefficients with the lower index larger than the upper. In a uniformly sampled coordinate $m$-face the expected retained density is $p(H)$. Conditional on including a given missing edge, the other $m-1$ free directions form a uniform subset of the other $n-1$ directions. The edge is individually addable on this face precisely when those directions avoid every one of its $s$ detour axes. Apply the matching extension inside each face and take expectations. This also applies to actual maximizers by setting $p(H)=P_n$.

## An exact obstruction using alternating Hamming layers

Take all cube edges whose lower endpoint has even Hamming weight. For $n\ge2$ this gives exactly $n2^{n-2}$ retained edges, by the binomial theorem on the other $n-1$ bits. Each square has exactly two retained sides, meeting at the lowest or highest corner. Every missing edge is individually addable.

The missing interfaces join levels $k,k+1$ for odd $k<n$. Adding edges preserves square-freeness exactly when the added edges on every such interface form a matching. In fact, two added edges at a common lower or upper endpoint complete the square with the other two sides already retained. Conversely, every potential square uses two added edges on the same interface at a common endpoint. Thus the exact maximum number of added edges is
$$
 A_n=\sum_{\substack{k<n\\k\ {\rm odd}}}\min\left\{\binom nk,\binom n{k+1}\right\}.
$$
The inclusion graph of two consecutive levels is biregular. Counting edges from any subset of the smaller level gives Hall's condition for a matching saturating that level. Such matchings can be chosen separately on all the disjoint interfaces.

Since the matched vertices are disjoint, $A_n\le2^{n-1}=2|U|/n$. Moreover $A_n=(1-O(n^{-1/2}))2^{n-1}$. Indeed, the paired layers account for all but at most two vertices and the sum of the absolute successive binomial differences is at most twice the central binomial coefficient. In any maximizing extension, every remaining vacancy has exactly one or two three-edge detours. Each incident matching edge on its missing interface gives a distinct detour. At least one exists because its endpoint on the smaller level is matched, and there is at most one at either endpoint. This yields saturated graphs of density $1/2+(1-O(n^{-1/2}))/n$ whose entire missing edge set has bounded detour multiplicity.

The example rules out a dimension-independent positive augmentation fraction for arbitrary restrictions with many free holes. The result leaves open stronger bounds using the excess density or special restrictions of global maximizers.

## Verification

Run `node free_edge_augmentation.js` and compare stdout with `free_edge_augmentation.json`. The replay verifies every vertex and square in the product matchings, constructs the alternating-layer extensions by bipartite matching, counts the detours of every remaining vacancy, and counts conditional free edges directly over coordinate faces. These are graph-theoretic results and finite replays. No unrestricted solution is claimed.
