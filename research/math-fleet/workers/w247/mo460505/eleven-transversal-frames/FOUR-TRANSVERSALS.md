# At most three fully transversal C11 block orbits

Any Steiner 2-(66,6,1) direction design with an eleven-action has **at most three** block orbits transversal across the six eleven-point layers. If three occur, each layer has one triple, two doubles, six single entries and four zeros among the thirteen base blocks, by the complete 20,772-frame calculation in the README.

To exclude four, every layer has the one-triple profile, since the alternative layer type only has three singles. Remove any four transversal representatives. The remaining nine multiplicities on each layer form the sorted row 000011223. Each column sums to six and two different layer rows have scalar product seven. The exact integer row search gives 1,320 ordered-layer matrices after quotienting by column permutations. Permuting layers gives four classes, respectively with 720, 240, 240 and 120 distinct ordered-layer matrices. The fourth class contains an entirely transversal remaining column, ruled out by [the five-transversal obstruction](FIVE-TRANSVERSALS.md).

For the other three classes, use the same twenty internal profiles per layer as in the five-transversal proof. Normalize the four chosen transversals by translation, row permutation and a common nonzero multiplier. On the first pair of anchor layers, the remaining difference set for the transversals has one of the four affine four-subset types of F11: {0,1,2,3}, {0,1,2,4}, {0,1,2,5} or {0,1,3,4}. Every other layer has a length-four vector with first coordinate zero. The other three coordinates are a permutation of distinct nonzero residues, so there are exactly 720 choices at a layer. For each such vector and each of its twenty internal profiles, the pair test from the five-transversal argument computes all allowed covered differences against the two anchors. Joining the remaining layer domains enforces the pair test on all fifteen layer pairs.

| Nine-block computation | Class 1 | Class 2 | Class 3 |
|---|---:|---:|---:|
| Globally pair-compatible profiles and transversal positions | 837 | 920 | 682 |
| Complete nine-block assemblies | 0 | 0 | 0 |

For each of the **2,439** surviving profile settings, two distinct final checks test all remaining relative shifts.

* The first allows every translated rectangle cover independently on each pair of layers. A selected cover fixes the difference of two unknown cell origins modulo eleven for each involved block. The recursion processes all layer pairs, combining these equations with a weighted union-find and backtracking. A consistent choice would give actual coordinates in every occupied cell.
* The second constructs physical blocks directly. For each of the nine blocks, it fixes one nonempty cell origin at zero and tries all eleven shifts in every other cell. It keeps precisely those placements whose C11 pair columns are distinct and disjoint from the four initial transversal blocks. A row-by-row exact-cover search then chooses a placement for every residual block with no repeated pair column. Thirteen orbit representatives would cover all 195 columns and determine a full 66-point design. This second check uses no relative-shift equations or union-find.

Both checks exclude every candidate in all three classes. Run `node four-transversals.mjs` to verify the full receipt, including the separate counts for all four normalized anchor types. This excludes the indicated incidence pattern, while C11 direction designs having fewer transversals remain under investigation.
