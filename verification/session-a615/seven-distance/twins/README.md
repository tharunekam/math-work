# Contracted parent matrices

Session sess-20261210-0059-a615. The target theorem is `Cage70.Twins.classify_unbased`.
The Lean files import in this order.

1. `ClassifierTwinsMatrix` defines a six-by-six Boolean matrix and the 174 indexed representatives. Row i uses bits 6i through 6i+5, starting with column 0.
2. `ClassifierTwinsRows` proves preservation of the constraints. All 48 parent permutations have checked inverses. They preserve sibling pairs. The first eight fix 0 and 1. Swaps within and between the last two row pairs put them in increasing order by minimizing a base-64 key.
3. `ClassifierTwinsFinite` gives the column changes reducing the first row pair to fourteen possibilities. Each eligible suffix gets a 21-bit witness. Its low eight bits name the representative, the next two six-bit fields select permutations and the top bit chooses whether to interchange the colors. The kernel tests the representative class, fixed-parent requirements and all 36 entries.
4. `ClassifierTwinsCover` proves that each feasible input reaches such a page and suffix. A row cannot meet both members of a sibling pair. Two sibling rows have disjoint supports. A column with three entries lies in the supports of all three row pairs. The test on column zero in the single-deficit case forbids support in two pairs. The short-path case requires at least eight entries.
5. `ClassifierTwins` sends minimum-degree parents to zero independently on both sides. With a total of at least eleven and six degrees at most two, every entry away from this minimum position must equal two. The short-path case already has its distinguished positions.

| Situation | Initial row pairs | Ordered suffixes | Representative indices |
|---|---:|---:|---:|
| 12 matches | 2 | 24 | 0–8 |
| 11 matches | 9 | 68 | 9–43 |
| Unique short path and 8 to 10 matches | 3 | 462 | 44–173 |

`python3 witnesses.py` reproduces the numerical witnesses. The proof needs no trust in that script or a count of the orbits. It proves coverage of the permitted set and makes no minimality claim. Completion of the remaining incidence graph is a separate step.

The independent action in `witnesses.py` visits 22,176 distinct labeled matrices with prescribed distinguished vertices. Matching sizes 12, 11, 10, 9 and 8 contribute 5,760, 3,072, 128, 2,432 and 10,784 matrices respectively. Running `python3 compare.py` extracts every six-by-six parent relation in both orientations from the 174 entries of `../replay/TwinStarts.lean`, checking the agreed bit order and the correspondence at every index. It also rebuilds every arc of the radius-three trees, ordered matches and assigned fourth-level leaves to compare both 1,225-bit tables in full. These numerical cross-checks are separate from the kernel proof.

The pinned checker passed on worker commit `7fd79cf17b6e5e000aa62333307b7235199b0c8d` in [run 48470608692](https://github.com/tharunekam/math-work/actions/runs/48470608692). Total checking time for the five modules was 30.26 seconds. The checked directory includes the original ZIP, every full stdout and each module's command, hashes and axiom list.
