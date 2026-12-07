# Exact skyline packing search

The twelve inventories are complements of independently replayed 102-square tilings inside the labels from 1 through 52. Each complement has total area 198². The saved inputs bind every complement to its first square and to the earlier source archive.

Every column in a search state is filled continuously from the bottom. The next rectangle starts at the leftmost empty cell in the lowest incomplete row. In a complete tiling, the rectangle covering that cell must have that exact lower-left corner. A rectangle extending lower would intersect an already filled row, and one extending left would intersect the filled part of the current row. Trying both orientations of every remaining label therefore enumerates all completions of the state.

For each remaining label k, a horizontal or vertical cross-section contributes either k or k+1. A subset-sum calculation uses each remaining label at most once. Every free horizontal interval and every free column height must be representable by those lengths. The search prunes a state when any interval fails that necessary condition.

For a threshold b, every remaining rectangle with label at least b has both dimensions at least b. All its cells must lie in horizontal free runs of length at least b, and in columns with free height at least b. The sum of the areas of those rectangles must fit each capacity. The implementation computes the two capacities independently from the current skyline.

The strengthened capacity counts the intersection of the two admissible cell regions. For a horizontal free run of width r and a column whose remaining height is h, its cells contribute to the histogram bucket min(r, h). Its suffix sum at b contains every cell of every remaining rectangle whose label is at least b. The same area inequality therefore also holds for that intersection.

A sliding-window maximum also checks that the largest remaining rectangle has some placement above the current skyline. If the globally largest label is still pending, this check includes its canonical orientation and center bounds. Every completion supplies such a placement. A failed placement domain therefore excludes the state.

For a prefix of the original inventory, let M be the sum of k+1 over its small labels, and let T be the next label. If M<T, every small tile has distance at least T from all four sides of the square. The calculation always uses the original inventory.

To prove the bottom margin, suppose a bottom cell belongs to a small tile. Follow its column through the initial chain of small tiles. This chain has height c with 0<c≤M<T. A first large tile must occur because the square contains a large tile and has height at least T. That first large tile starts at height c and has width at least T. Every bottom tile below its width must be small, since a large bottom tile would reach above c and overlap it. The widths of all small tiles sum to at most M<T, so they cannot cover that interval. Hence every bottom tile is large. Those bottom tiles fill the entire bottom band of height T. The other three margins follow by reflections and transposition. The implementation takes the strongest qualifying prefix margin for each label.

The margin check applies to fresh placements, previously cached choices, and the largest-remaining-tile placement domain. When resuming an earlier frontier, the implementation discards descendants starting at the first already placed tile that violates a margin. It retains the preceding frame and its already advanced cursor. Cached choices advance their cursor before an invalid choice is skipped. These operations preserve every unexplored completion compatible with the proven margins.

The subset-sum check also uses the original boundary margins on each cross-section. For a column x, a rectangle meeting it must have margin at most min(x, S−1−x). Each rectangle on that line contributes its full height once to the free segment. Columns of equal skyline height require the same segment length. The column nearest an outer edge admits the fewest labels, so its subset condition implies the analogous condition for every farther column in that group.

In a horizontal band [b,t), the free runs are constant. Its nearest-edge row has distance min(b,S−t). Every rectangle filling a free run on that row has margin at most this distance and contributes its entire width. Each required horizontal length therefore belongs to a subset sum using those eligible labels. The implementation caches achievable sums by the resulting remaining-label mask.

Each small tile needs enough space in the segment it crosses. For a segment [a,b) and margin m, its interval lies in [a,b) intersected with [m,S−m). A clipped length smaller than k excludes both orientations. A length equal to k allows only the orientation contributing k. The subset calculation therefore restricts the two optional lengths separately for each label.

A full-height column separates the remaining empty cells on its two sides. Each maximal interval of incomplete columns forms a connected component because its top row is empty across that interval. Its area equals the sum of S minus the column heights. Each remaining rectangle belongs entirely to one component, so each component area must be a subset sum of the remaining tile areas. For two components, the complementary subset fills the second area. Three reachable examples were independently rasterized and flood-filled. Their unattainable component areas were checked by enumerating every subset directly.

The largest label has distinct side lengths. A transpose fixes its orientation, and reflections place its center in the lower-left quarter. These square symmetries preserve existence. The controls recover each of the eleven known complete squares with this symmetry reduction enabled and disabled.

Every accepted candidate is replayed cell by cell. The current frontiers are ongoing finite searches. A saved running frontier carries no impossibility conclusion. The twenty-two complete-square controls and three impossible-square controls all passed.

To continue each saved frontier for a fixed number of additional nodes, run the following command from this directory.

```sh
node resume-skyline.mjs skyline-frontiers-v3-5520000.json skyline-frontiers-next.json 100000
```

The original control and search execution used the same factory and replay functions in the available JavaScript runtime. The command-line wrapper awaits execution after the local executor reconnects.

## Component color and area constraints

Color the integer cells by parity of x+y. Every oblong has even area and an even side, so every oblong has equal color populations. The uncovered cells between two full-height columns form a connected component. Every remaining oblong lies in one such component, hence each component has equal parity populations.

For either diagonal coloring x+y or x−y modulo 3, an oblong with label k congruent to 0 or 2 gives equal populations of all colors. When k is congruent to 1, a modulo-3 strip decomposition leaves a 1-by-2 rectangle or its transpose. It supplies one cell to each of two colors and none to the third. For a component of area A and largest color count C, at least 3C−A of its oblongs must have labels congruent to 1. The maximum of the two diagonal lower bounds applies to the same oblongs. These bounds add over disjoint components.

The exact subset-sum refinement records attainable areas separately by the number of labels congruent to 1. A component needs an attainable pair with its exact area and at least its own lower bound, leaving enough exceptional labels for all other components. With two components the complement automatically has the required area. With three or more components each test is necessary and a consistent simultaneous partition can require further checks.

The self-contained skyline kernel includes the color scanner validated in commit 29ba5e8155bd97e97ecbc287ebaf02480bae63e2. All 37 reference inventories, 148 previous-version resumptions and 22 known 102-square packings retain their outcomes. On the reference instances the plain search took 2704 nodes and the symmetric search 808. The independent abstract subset controls found 145 cases where separate area and color tests passed and their joint requirement failed.
