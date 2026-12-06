# Exact repair distance for four vertex classes

Let a uniform triple system on four labeled vertices have $k$ edges. Replace its vertices by independent classes of sizes $a ≤ b ≤ c ≤ d$. Each base edge lifts to all triples choosing one vertex in each of its three classes. Count each addition or deletion as one edit.

| Base edge count | Minimum edits to eliminate single-edge quartets and tetrahedra | Single-edge quartets in the input |
| --- | ---: | ---: |
| 0, 2, 3 | 0 | 0 |
| 1 | $abc$ | $abcd$ |
| 4 | $abc$ | 0 |

The result permits repairs that split the four classes. For positive class sizes, every transversal of a repaired graph restricts to a clean graph on the four labels. A one-edge or four-edge base must change at least one face on each transversal. The existing weighted transversal bound charges at least the cheapest face, of weight $abc$. Toggling the face opposite a largest class attains that bound. A one-edge quartet upstairs must project injectively to the unique four-set downstairs. If a class is empty, at most three colors occur and the input is already clean.

## Verification

`W390FourPart.lean` derives the lower bound and exact single-edge count. `W390FourPartRepair.lean` constructs an optimal repair, quantifies over competing uniform clean repairs, and covers a missing class. Both are worker research modules with native verification pending.

Run `node verification/check_four_part_distance.js` from this directory to reproduce `verification/four-part-distance.json`. The calculation builds the exact edit-distance function to the clean graphs on each order through six, checks its shortest-path equations, and compares it with the formula for all 87,376 color-map and four-vertex-template pairs. It includes all 1,048,576 labeled six-vertex graphs and 65,536 six-vertex pullbacks. The registered H2 submission uses the original 32-module proof.
