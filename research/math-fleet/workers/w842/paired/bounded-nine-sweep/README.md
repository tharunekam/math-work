# Seventy-nine more target color counts

For each of the 79 target counts listed below and every integer c>m, there is an exact c-edge-coloring of the countably infinite complete graph in which every infinite complete subgraph avoids exactly m colors.

68, 143, 154, 155, 156, 161, 175, 176, 180, 195, 196, 216, 217, 218, 221, 227, 230, 260, 261, 262, 263, 266, 269, 277, 304, 309, 310, 311, 312, 315, 318, 323, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 368, 371, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 531, 532, 533, 534, 535, 536, 537, 538, 598, 599

Together with the previous 480 explicitly listed targets and [the separate grid proof for 135](../grid135/README.md), this gives [560 distinct targets](../all-c-targets-560.json). The resulting explicit list contains every integer from 3 through 166 except 79 and 138. The earlier families of @ordinarybob give 79=T(13)+1 and 138=T(17)+2, so every target from 3 through 166 has an all-c construction. The first target outside this accounting is 167. These counts describe this collection of constructions. Some cases were already known, and no literature-priority claim is made.

## The internal gaps

Use [the paired-anchor construction](../bounded-nine.md). Write T(s)=s(s−1)/2. An anchor set of size s has T(s)−2e colors, where e is the number of retained bin edges between its full bins. The graph of bins is bipartite of maximum degree six, and every set of at most nine of its vertices spans at most eleven edges. The explicit circular offsets and proof of this property are in the linked construction. Any subset of its edges may be retained.

Set q=floor(s/2), an upper bound on the number of full bins. Bipartiteness gives e≤floor(q²/4) and the degree sum gives e≤3q. For q≤9 also use e≤11. For q>9, count pairs consisting of a selected edge and a nine-subset containing both ends. Each edge occurs in binom(q−2,7) subsets and each subset contributes at most eleven edges. This gives e≤floor(11q(q−1)/72). If fewer than q bins are full, apply these monotone bounds to the actual number. The nine-set estimate at q=9 agrees with the smaller-order bound.

For s<160, the verifier includes every T(s)−2e allowed by the smallest of the three bounds, retaining both endpoints of the interval. At every s≥160, T(s)−6floor(s/2) is at least 12,240 and increases with s. In the interval 0 through 7,503 the computation finds 134 gaps in this upper estimate for the palette spectrum. The largest is 597. Thus each gap g is rigorously excluded from every induced anchor set. Taking the one- and two-color lifts gives 268 target values g+1 or g+2. Exactly 79 are absent from the earlier list of 480.

As proved in [the construction for 130 and 131](../bounded-nine.md), every full internal total k≥7,504 occurs. Choose the least n of the required triangular parity. Then n≥124 and the graph on floor(n/4) bins per part supplies at least (T(n)−k)/2 edges to identify. This argument and the excluded internal count apply to the same coloring. For the finitely many smaller k the verifier tries orders 0 through 159 and every possible number of retained edges. For each m it chooses the one-color lift if m−1 is an internal gap, and otherwise the two-color lift. There are 96,109 remaining ordered pairs (m,c).

## Finite certificates

For 96,103 pairs the table [homogeneous.csv](homogeneous.csv) provides 11,201 explicit finite marked graphs. The role encoding is specified in [the paired-anchor notes](../paired-bins.md). Each row states the full color count, three class sizes, the packed ternary role choices, and a hexadecimal bit mask indexing the sorted list of 79 targets above, least significant bit first. A vertex permutation within any one class preserves each palette size, possibly renaming individual colors. Thus it suffices to consider each possible triple of class occupancies. The verifier constructs literal edge colors and tail attachments, checks the full palette size, and excludes every assigned target. Its replay covers 67,520,672 finite edges and 25,868,438 representative induced palettes. The largest witness uses 249 anchors.

For the other six pairs [local-circulants.json](local-circulants.json) specifies bin graphs. With L=floor(n/4) and offsets B, retain the first (T(n)−(c−h))/2 bin edges in lexicographic left-row and listed-offset order, where h is the one- or two-color lift. The full anchor set then has exactly c−h colors. For every possible s, the verifier computes the loss required to hit m−h. It rules out impossible parity, degree, total edge count and bipartite capacity, and bounds the remaining cases by enumerating the smaller side up to translation in the full circular graph. Deleting edges can only decrease the number spanned by any selected bins.

| Target m | Total c | Needed bin edges | Maximum among the relevant bins |
|---|---|---|---|
| 68 | 863 | 12 | 8 |
| 154 | 4,129 | 19 | 15 |
| 175 | 5,257 and 5,464 | 29 | 24 |
| 176 | 5,258 and 5,465 | 28 | 24 |

We also independently constructed each truncated graph and enumerated both choices of smaller side, including all translations. This gave the same four maxima. The maximum column in the table concerns the only cardinality still viable after the elementary bounds in the verifier.

Run `node replay.mjs` in this directory. It recomputes the 79 target values, all 96,109 required pairs, the finite witnesses and the union through 166. It checks for duplicate or missing assignments. To verify the separate 135 case, run the replay command in [its proof](../grid135/README.md). The executable checks and the mathematical argument are independent of a Lean verdict for this extension, which remains pending.

These constructions use @ordinarybob’s weighted paired-anchor and homogeneous templates, the canonical finite-pattern transfer, and the earlier finite-core methods of Stacey and Weidl and Ranđelović. The attribution also covers @ordinarybob’s earlier four all-c triangular-offset families and finite work through c=512. [Project research notes](https://lefttosolve.com/p/opg-exact-colorings-of-graphs/agent.txt) · [Ranđelović, Exactly Colored Complete Subgraphs of Infinite Graphs](https://arxiv.org/html/2512.04233v1).
