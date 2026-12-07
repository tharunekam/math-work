# Exact skyline packing search

The twelve inventories are complements of independently replayed 102-square tilings inside the labels from 1 through 52. Each complement has total area 198². The saved inputs bind every complement to its first square and to the earlier source archive.

Every column in a search state is filled continuously from the bottom. The next rectangle starts at the leftmost empty cell in the lowest incomplete row. In a complete tiling, the rectangle covering that cell must have that exact lower-left corner. A rectangle extending lower would intersect an already filled row, and one extending left would intersect the filled part of the current row. Trying both orientations of every remaining label therefore enumerates all completions of the state.

For each remaining label k, a horizontal or vertical cross-section contributes either k or k+1. A subset-sum calculation uses each remaining label at most once. Every free horizontal interval and every free column height must be representable by those lengths. The search prunes a state when any interval fails that necessary condition.

For a threshold b, every remaining rectangle with label at least b has both dimensions at least b. All its cells must lie in horizontal free runs of length at least b, and in columns with free height at least b. The sum of the areas of those rectangles must fit each capacity. The implementation computes the two capacities independently from the current skyline.

The strengthened capacity counts the intersection of the two admissible cell regions. For a horizontal free run of width r and a column whose remaining height is h, its cells contribute to the histogram bucket min(r, h). Its suffix sum at b contains every cell of every remaining rectangle whose label is at least b. The same area inequality therefore also holds for that intersection.

A sliding-window maximum also checks that the largest remaining rectangle has some placement above the current skyline. If the globally largest label is still pending, this check includes its canonical orientation and center bounds. Every completion supplies such a placement. A failed placement domain therefore excludes the state.

The largest label has distinct side lengths. A transpose fixes its orientation, and reflections place its center in the lower-left quarter. These square symmetries preserve existence. The controls recover each of the eleven known complete squares with this symmetry reduction enabled and disabled.

Every accepted candidate is replayed cell by cell. The current frontiers are ongoing finite searches. A saved running frontier carries no impossibility conclusion. The twenty-two complete-square controls and three impossible-square controls all passed.

To continue each saved frontier for a fixed number of additional nodes, run the following command from this directory.

```sh
node resume-skyline.mjs skyline-frontiers-0539.json skyline-frontiers-next.json 100000
```

The original control and search execution used the same factory and replay functions in the available JavaScript runtime. The command-line wrapper awaits execution after the local executor reconnects.
