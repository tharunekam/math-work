# Four published pencils require at least 18 block replacements

The three 66-direction designs classified with an order-13 automorphism and the [Banakh–Hetman–Ravsky design of group order 20](../../fourth-published-design/README.md) admit no nonempty Steiner trade of volume at most **17**. This proves a lower bound of 18 original six-blocks that every genuine point pencil must lose relative to every labelled copy of every one of these published designs. Equality with a published design was separately excluded by the four thirteen-direction section maxima 22, 24, 24 and 22. The result concerns the distance of all possible complete design tables; it makes no assumption about automorphisms of a putative geometry or of its pencil.

The [positive-support search and proof](../README.md) apply verbatim with the respective point orbit representatives. A point of minimum positive multiplicity is two or three throughout the radius, since minimum multiplicity four would need at least 19 original blocks. Each anchor through a multiplicity-two point has a nontrivial repartition into two five-sets; each multiplicity-three anchor uses three original blocks. The search examines every possible positive support satisfying the multiplicity restrictions and checks whether its covered pairs admit an exact cover by new six-cliques. Even the largest clique count among the surviving candidates is too small to replace its original blocks.

| Direction design | Minimum multiplicity | Anchors | Search nodes | Candidate supports | Largest number of candidate new blocks | Complete trades |
|---|---:|---:|---:|---:|---:|---:|
| 1 | 2 | 39000 | 4914028 | 177 | 7 | 0 |
| 2 | 2 | 39000 | 5267111 | 100 | 9 | 0 |
| 3 | 2 | 39000 | 5512080 | 174 | 6 | 0 |
| 4 | 2 | 48750 | 6105449 | 155 | 5 | 0 |
| 1 | 3 | 1144 | 780469 | 1 | 0 | 0 |
| 2 | 3 | 1144 | 790491 | 1 | 0 | 0 |
| 3 | 3 | 1144 | 801491 | 1 | 0 | 0 |
| 4 | 3 | 1430 | 984140 | 0 | 0 | 0 |

The labels of the first three designs are the Zagreb source labels. In the fourth design, labels 1–20, 21–40 and 41–60 are the regular point orbits of the finite group, 61–65 form the five-point orbit and 66 is fixed. The program develops Example 3.1 of the published construction, checks every point pair and every group permutation, and verifies all four point-orbit lists before running the searches.

With Node.js and a C++17 compiler, run `node verify.mjs 17` in this directory. The driver constructs input bytes, recompiles the enumerator, recomputes every stopping set, independently enumerates the negative halves and compares its eight outputs with `radius-17.json`. A candidate that satisfies the multiplicity condition early is expanded through the full radius, including possible supersets. The smaller three-design raw outputs remain in the parent directory.
