# W878 incidence classification search

The exact target is H2 of upstream reduction blob `c8d6e2b17edd334aca4e02370ba035aa93f27e95`. An input is a cubic, bipartite incidence graph on 35 points and 35 lines. Distinct points share at most one common line. Two distinct points have at most one common neighbor in their point-collinearity graph. These conditions exclude every incidence cycle of length 4, 6, or 8.

The finite computation selected a rooted incident point-line pair. Removing their common edge for the outward expansions gives two binary trees of depth four, each with 31 vertices. The remaining vertices are four points and four lines. All saturated internal vertices are already determined. The residual vertices of each color are the sixteen depth-four leaves followed by four excess vertices.

1. `excess_partition.py` examines all 65,536 excess matrices. It keeps subcubic forests and takes the least 16-bit mask under all independent row and column permutations. This produces 69 orbits.
2. An excess vertex can meet at most one opposing leaf per eight-leaf half. Two neighbors in the same half would give a cycle of length at most eight. Degree three then forces an excess neighbor, leaving 22 orbits. `leaf_attachments.py` enumerates the assignments of the available extra vertices to each half. Its recursive cell split considers all bipartitions of the assigned labels. Sorting the two child patterns is precisely a child swap of the fixed binary tree. At a leaf, at most two extra neighbors fit.
3. `partial_patterns.py` rejects short cycles consisting of two attachments, a path through the extra forest, and a path through the fixed tree. For each surviving pair of trees, it quotients the action of the automorphisms of the chosen excess mask. It first chooses a least point-extra pattern under its projected row group, then a least line-extra pattern in the stabilizer of the point-extra pattern.
4. `complete.cpp` inserts all the chosen edges. It rejects every new edge with a path of length at most seven already connecting its endpoints. It fills the remaining leaf degrees by choosing an unsaturated vertex with the fewest candidate neighborhoods. A vertex needing two neighbors must take one from each half, and the search enumerates every permissible pair. It rechecks the radius after inserting the first member of a pair. A surviving degree-three graph is emitted with every remaining leaf-leaf edge.
5. `rooted_models.py` surveys the registered models over all 315 rooted incidences. `model_fixture.py` converts a selected root from each model into the search format. In each fixture the emitted completions contain the exact known residual edge set.

## Numerical reproduction

Run with Python 3 and a C++17 compiler that supports unsigned 128-bit integers. Use a separate writable checkout for raw search output. From the worker directory run the following commands.

```sh
c++ -O3 -std=c++17 -Wall -Wextra search/complete.cpp -o search/complete
python search/excess_partition.py --out search/excess-partition.json
python search/leaf_attachments.py
python search/run_masks.py 4382 4396 4397 4398 4412 4414 4458 4459 4668 4669 4680 4681 4683 4697 4698 4699 4700 4702 4732 4954 4970 4972
python search/summarize.py
python search/replay_archive.py
```

The exhaustive numerical run visited 979,841 attachment representatives and 2,609,356 recursive nodes. It emitted 1,532 labelled completions. The compact archive preserves each representative's node and completion counts, plus the full edge list of each emitted graph. Its replay regenerates the deterministic representative sequence and compares all case, row and positive-output SHA-256 digests with the receipt. The proof obligation left for Lean is that every input reaches this search in a permitted normalization and that the negative and positive outcomes imply the registered conclusion.
