# Complete (2,5,6) partition under the inherited 18-site rank hypotheses

All 262 angular words in 15 diameter-graph patterns are excluded for this partition. The hypotheses are 18 sites in the plane, exactly 13 diameter endpoints, eight positive distance ranks, and the geometric fan and rank constraints used by W05. All 8,192 masks were regenerated independently to check membership. The exact serialized (2,5,6) rank input has SHA-256 `c33ff14990d041d973ae27f76389901d0cbf69fb6a960076744fc0ededc7e81e`.

| Source of the exclusions | Graphs | One angle | Two angles | Three angles | Words |
| --- | ---: | ---: | ---: | ---: | ---: |
| W05 checkpoint 32 | 4 | 4 | 22 | 0 | 26 |
| W05 checkpoints 33–39 and the checkpoint 40 audit | 3 | 5 | 52 | 0 | 57 |
| W05 checkpoint 40 inputs, completed through checkpoint 83 | 8 | 8 | 141 | 30 | 179 |
| **Total** | **15** | **17** | **215** | **30** | **262** |

The three portions are disjoint by marked indices, removal mask and word. Checkpoint 32's four successful batches covered 80 assignments. Checkpoint 33 resolved 156 assignments and retained ten assignments plus two interrupted words. Checkpoint 34 eliminated four residual assignments. Checkpoint 36 eliminated two further residual assignments and all three assignments in the interrupted words. Checkpoint 39 eliminated the last four. Checkpoint 40 independently checked these four exclusions across 384 tuples and 2,490 archived polynomial inputs.

The 179-word complement contains 149 one- and two-angle words and 30 three-angle words. Checkpoint 40 closed 130 of the former and checkpoint 41 closed seven more. Checkpoints 42–53 closed the remaining 12. Checkpoints 54–83 each close one of the 30 three-angle words in the original file order. Each new result binds to reconstructed within-component distances, the word's inclusive rank intervals and an exact polynomial or planar-geometry obstruction.

| Marked indices | Removal mask | Words | Three-angle words | Initial records |
| --- | ---: | ---: | ---: | --- |
| 0,1,2,3,5 | 38 | 7 | 0 | CP32 |
| 0,1,2,4,5 | 19 | 6 | 0 | CP32 |
| 0,1,2,4,5 | 38 | 6 | 0 | CP32 |
| 0,1,2,4,5 | 50 | 7 | 0 | CP32 |
| 0,1,2,5,10 | 1027 | 19 | 0 | CP33 |
| 0,1,4,5,9 | 19 | 19 | 0 | CP33 |
| 0,1,4,9 | 19 | 19 | 0 | CP33 |
| 0,1,2,3,4 | 19 | 22 | 5 | CP40 |
| 0,1,2,3,4,5 | 19 | 12 | 2 | CP40 |
| 0,1,2,3,4,5 | 25 | 12 | 2 | CP40 |
| 0,1,2,4 | 19 | 21 | 6 | CP40 |
| 0,1,2,5 | 38 | 25 | 2 | CP40 |
| 0,1,3,4 | 19 | 21 | 6 | CP40 |
| 0,1,4 | 19 | 41 | 5 | CP40 |
| 0,1,4,5 | 19 | 25 | 2 | CP40 |

The historical graph count of 102 already included the four CP32 exclusions. Integration now accounts for three CP33 graphs and eight CP40 graphs, leaving **91**. A separate count of 70 depends on validating earlier (3,3,7) and (2,4,7) archives as well. This partition result is a conditional computational reduction. The full 18-site geometry and the all-n Lean theorem remain open.

The next partition in the W05 order is (3,4,6), with ten graphs and 326 words. Its regenerated file has SHA-256 `f1793cd9e2281f1acfffee3284650f958f5c2f8dd95cd8d08b5436da21762975`. The first word is `1011001011010` under marked indices (0,1,2,3,4,5), mask 37.

[W05 sources and receipts](https://github.com/tharunekam/math-work/tree/cf7149ac5323605ee65efe96c7904247474ee08a/research/math-fleet/workers/w05/runs/20261203T2355Z-jsp000899)
