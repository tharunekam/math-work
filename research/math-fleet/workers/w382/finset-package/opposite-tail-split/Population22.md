# Opposite capacity for every 22-point half

If a four-term-progression-free set on 90 consecutive sites contains 22 points among the first 45 sites, its final 45 sites contain at most 18 points. Reflection therefore yields the registered R2.H2 implication when the larger half has size 22.

The W382 owner previously established this bound over all 265,779 half-words, first through seven generation jobs and 24 geometric ranges, then through universal catalogue routing. This independent certificate uses induced capacities on 23 sites and direct progression checks on the residual 90-site boards. [Earlier complete numerical source](https://github.com/tharunekam/math-work/commit/847bc29969b87a7da8c236b1f480fda0324b60d5) · [Original seven-lane run](https://github.com/tharunekam/math-work/actions/runs/47552406752) · [Earlier universal kernel routing](https://github.com/tharunekam/math-work/commit/abba72ad02a3d45f4be4be4e087bd92c23768c5d) · [Its run](https://github.com/tharunekam/math-work/actions/runs/47670662559)

Two algorithms generate all left words and compare their sorted physical masks exactly in disjoint pieces. The first splits sites by parity. It intersects packed lists of opposite words whenever two selected sites complete the fixed parity half of an odd-step progression. The second constructs a conflict graph conditioned on one parity word. It partitions the available vertices into classes of mutually conflicting sites to bound the remaining independent-set size. When adding a vertex, completed subsets of an even-step progression forbid a vertex or introduce a new conflicting pair. The parity ceilings 14 and 13 follow by direct enumeration of all masks of 23 and 22 sites. The second classifier visits 5,482,918 nodes.

| Selected even sites | Selected odd sites | Complete physical words |
|---:|---:|---:|
| 9 | 13 | 4,146 |
| 10 | 12 | 44,990 |
| 11 | 11 | 111,300 |
| 12 | 10 | 87,541 |
| 13 | 9 | 17,144 |
| 14 | 8 | 658 |

For each left word, seek 19 opposite points with the 22-near and 23-far decomposition. The induced capacity recurrence and the separate subset maximum transform agree on all 8,388,608 far masks. Of 81,694,967 near subsets, 36,624,290 survive the near-only progression constraints. Exactly 4,467 states on 2,331 left words still meet the target under the preliminary capacity bound. Their deletion proofs take 13,933 nodes, with maximum depth 4 and maximum size 15. Independently, the verifier constructs every internally free far word of the needed size in each of these states. Each of the resulting 12,041 physical 90-site boards contains a four-term progression. [Capacity recurrence and local completeness proof](OppositeWindow.md)

| Preliminary opposite bound | Left words |
|---:|---:|
| 14 | 346 |
| 15 | 16,448 |
| 16 | 92,901 |
| 17 | 117,575 |
| 18 | 36,178 |
| 19 | 2,303 |
| 20 | 28 |

Run `node verify-22.cjs` to reproduce the two exact half-word enumerations, the independent capacity tables, the remaining progression checks and the report in `capacity-22.json`.
