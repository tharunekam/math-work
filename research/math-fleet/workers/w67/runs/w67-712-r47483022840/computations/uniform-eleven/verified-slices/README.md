# The exact uniform eleven-colour maximum

The maximum number of accepted ordered triples is 732 out of 1,331, attained over all 40 of the ordinary 102-edge isomorphism types. The row data gives one maximizing orientation for each of 2,772 ordinary skeletons. It also gives the exact automorphism order of each *ordinary* skeleton.

| Ordinary edges | Maximum arcs | Ordered triples | Ordinary isomorphism classes |
| ---: | ---: | ---: | ---: |
| 101 | 38 | 720 | 7 |
| 101 | 39 | 723 | 196 |
| 101 | 40 | 726 | 2,312 |
| 101 | 41 | 729 | 217 |
| 102 | 40 | 732 | 40 |

For an ordinary triple family $H$ on eleven vertices, orient $i\to j$ when the repeated word $iij$ is present. The orientations have no antiparallel pair and the outgoing neighbourhood of $i$ is independent in its link graph $\{\{j,k\}:ijk\in H\}$. These conditions, with ordinary tetrahedron-freeness, exhaust the forbidden repeated-colour tetrahedra. A template with $E$ ordinary edges and $a$ arcs contributes $6E+3a$ accepted ordered triples.

## Completeness and the small edge range

The ordinary roster is the earlier order-eleven census, source Git blob `1be94bd44a2c213b441ecca0fce9752245056c2d`. Its 165-character edge strings use lexicographically increasing triples and their original labels. It includes all 2,732 types at 101 edges and all 40 at 102 edges, with none at 103. A larger ordinary family would have a tetrahedron-free 103-edge subfamily. The prior full census inventory is `7b340d0a3453eff2620432a18d3ac11aa6e65c99`, its representative audit through eleven is `93889a754f6f7e25763399925b944a1c06fe9f15` and its positive-map replay through eleven is `2d163b0ce17b76624be37f52104687970aaec71c`. These calculations reuse that roster.

Every two out-neighbours of a vertex yield a missing ordinary triple. The same missing triple can arise from at most one vertex because an antiparallel pair would otherwise occur. Hence $E+\sum_i\binom{d_i^+}{2}\le165$. With $a=11q+r$ and $0\le r<11$, discrete convexity bounds the sum below by $11\binom q2+rq$. Exhausting the integers $0\le E\le100$ and $0\le a\le55$ gives $2E+a\le243$. Consequently no smaller skeleton can tie 732. The independent replay checks this finite bound directly.

## The two independent optimization methods

**Outgoing sets.** For each unassigned source, exactly enumerate its maximal independent sets among targets still allowed by earlier choices. These sets suffice: if another allowed target can be added, inserting its arc either gains a unit or replaces an opposite arc owned by a still-unassigned source. Removing that opposite arc preserves the latter's independence. An earlier source pointing to the current one has already been excluded from its allowed targets. Repeating extends an optimum to a maximal outgoing set at the current source without decreasing its score.

The upper bound in each branch is the current score plus the sum of independent-set maxima for all remaining sources. If both independently maximal rows must point at each other, one endpoint must lose at least one unit. Vertex-disjoint mandatory pairs give a further integral lower bound on this loss. The native search keeps an explicit orientation attaining every reported maximum.

**Binary conflict refutation.** The second executable considers any maximum outgoing independent set for every source after the current direction exclusions, with no coupling between rows. If their total is smaller than the claimed maximum plus one, that branch is impossible. If two chosen rows point at each other, every feasible solution forbids at least one direction, producing a covering binary branch. With no such pair the local optima form a feasible full assignment. It refuted one more arc in all 2,772 cases.

The Python readback separately checks the input masks, every witness arc and tetrahedron, the numerical tail through 100 ordinary edges, and all ordinary automorphism orders by enumerating degree- and pair-codegree-preserving assignments that also preserve all triple incidences. The labelled ordinary counts are 30,412,512,900 at 101 edges and 182,039,550 at 102 edges.

## The row data

The tab-separated columns in `ordinary11-max-arcs-colex.tsv.gz` are the zero-based global row, ordinary edge count $E$, zero-based row in the corresponding source group, decimal ordinary colex mask, ordinary automorphism order, maximum arc count, ordered score, eleven comma-separated outgoing masks and optimizer node count. In the colex word, the bit at $\binom{k}{3}+\binom{j}{2}+i$ stands for $0\le i<j<k<11$. Within outgoing row $i$, bit $j$ means $i\to j$. The original roster labels are retained through the colex conversion.

The first 102-edge representative gives a witness with ordinary colex mask 15299271871623940275097486075822510458119758204158, automorphism order 8 and outgoing masks 1158, 600, 280, 1616, 289, 265, 293, 1062, 1666, 165, 38. It has 40 arcs.

## Reproduction

All inputs are included. From this directory run

~~~sh
python make-input.py order11.json.gz > ordinary11.txt
g++ -std=c++20 -O3 outgoing.cpp -o outgoing
g++ -std=c++20 -O3 refute-one-more.cpp -o refute-one-more
./outgoing < ordinary11.txt > rows.tsv
./refute-one-more ordinary11.txt rows.tsv
python check-rows.py order11.json.gz rows.tsv
gzip -dc ordinary11-max-arcs-colex.tsv.gz | cmp - rows.tsv
~~~

This is an exact finite native computation. The row encodings can be decoded without any compiler-specific integer library.
