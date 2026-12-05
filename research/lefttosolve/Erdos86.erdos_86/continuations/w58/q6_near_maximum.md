# How far a 131-edge graph can be from a six-cube maximizer

Exactly 543,928,320 labelled square-free subgraphs of \(Q_6\) have 131 edges. There are 432,230,400 with no empty square, 109,278,720 with one, and 2,419,200 with two. These are all the possibilities. The number with any one prescribed square empty is therefore \((109278720+2\cdot2419200)/240=475488\).

For the graphs with an empty square, the largest possible minimum number of single-edge changes to reach a 132-edge square-free graph is **25**. The 46,080 labelled graphs attaining that distance form one class with trivial stabilizer. Each has exactly one closest maximizer. Each misses one square. For graphs with two empty squares the largest minimum is five. Edge-change distance is the size of the symmetric difference. Since the target has one more edge, distance 25 uses 12 deletions and 13 additions.

| Minimum edge changes | Labelled graphs with one empty square | Labelled graphs with two empty squares |
| ---: | ---: | ---: |
| 1 | 93,795,840 | 1,658,880 |
| 3 | 12,119,040 | 576,000 |
| 5 | 1,981,440 | 184,320 |
| 7 | 645,120 | 0 |
| 9 | 322,560 | 0 |
| 11 | 46,080 | 0 |
| 17 | 46,080 | 0 |
| 21 | 92,160 | 0 |
| 23 | 184,320 | 0 |
| 25 | 46,080 | 0 |

## Enumerating one edge below the maximum

A least direction has at most 21 edges, leaving at least 110 edges in the two \(Q_5\) facets. Consequently the same four pairs of facet sizes as in the 132-edge search suffice. The five horizontal direction-count bounds, the independent rung sets and the facet symmetries are those of *q6_dense_proof.md*. Enumerating exact-size independent sets leaves 26,254 marked triples, including 5,521 with an empty square. The orbit-weighted count accounts for the possible choices of minimum direction and facet orientation, as in *q6_extremal_orbits.md*. As a separate check, summing all legal ways to add a single edge to the labelled 131-edge graphs gives 445,547,520. Each labelled maximizer occurs exactly 132 times in that count by deleting any one of its edges, which recovers the independently computed total of 3,375,360.

From an empty-face graph, a single edge can be added directly in 95,454,720 labelled cases. Changing the crossing set in a single direction can reach a maximizer in a further 2,442,240 cases. The remaining 13,800,960 admit no gain from reoptimizing any individual direction. This last assertion tests all six overlap graphs using the same exact bipartite matching criterion as in the extremal search.

## Computing the minimum edit distance

The input consists of the complete marked empty-face list and the 122 unmarked optimum representatives. Apply all 46,080 cube symmetries to each optimum representative. For each 131-edge input the minimum Hamming distance to the resulting masks is its exact edge-change distance. Duplicate isometric images of an optimum do not affect the minimum.

For the first pass index the inputs by their six directional masks. At distance at most five, at least one of the six masks agrees exactly by the pigeonhole principle, so comparing only pairs with a common indexed mask finds every candidate in that range. For the remaining 64 marked inputs compute the distance to every optimum image without that filter. Store one attaining mask for every input. The independent summary checks its size, all 240 faces, its symmetric difference with the input, the endpoint encoding, and the orbit-weighted count. All 5,521 attaining masks passed these checks.

A separate generator-based orbit traversal compared all 3,375,360 distinct labelled maxima with each of the four marked distance-25 inputs. The inputs lie in the same full-size cube orbit. Each has face histogram (1, 19, 24, 196, 0) and a unique nearest graph. The independent check is *q6_farthest_replay.py*.

The following hex masks use the convention of *q6_dense_proof.md*.

| 131-edge source | One closest 132-edge graph | Distance |
| --- | --- | ---: |
| `7bbde996fb6d96b9bed7873d4efa777ed736bee7bd6febbd` | `7bbde3b5fb6d9c9abed7877e4efa77dbd736bebdbd6febdb` | 25 |

This gives an obstruction to a proposed local repair of sparse empty faces. Even one empty square and total edge deficit one can require changing 25 edges to reach a maximizer in dimension six. The calculation measures distance to the optimum class, without imposing monotonicity on the intermediate graphs.

## Reproduction

Generate the complete dense \(Q_5\) catalogue and the 122 optimum representatives as in *q6_extremal_orbits.md*. The raw 5,521-row file is generated on demand and has SHA-256 `0d81afad0cccf11218a7ae39ba7eafb955c3778be295b478ef051a4e8d2d867f`. The complete per-input edit result has SHA-256 `10da1f450f25c7a866869b0c8896e3af9a06d87e1d079c67ea3af3a861cb7d96`.

```bash
./q6_dense_merge q5_dense_reps.txt --enumerate-empty-131 > q6_131_empty_raw.txt 2> q6_131_empty_raw.receipt
g++ -std=c++20 -O3 -Wall -Wextra q6_edit_distance.cpp -o q6_edit_distance
./q6_edit_distance q6_131_empty_raw.txt q6_132_classes.txt > q6_edit_results.txt 2> q6_edit_run.receipt
python3 -B q6_edit_summary.py q5_dense_reps.txt q6_131_empty_raw.txt q6_edit_results.txt
```
