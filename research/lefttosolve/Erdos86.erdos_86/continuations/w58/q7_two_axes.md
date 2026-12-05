# Replacing two entire directions in a seven-cube

For each of the 180 released 304-edge graphs and each pair of directions,
the greatest possible number of edges after a replacement that leaves an
empty square is exactly **303**. The same statement holds for each of the
364 distinct additional first-hop classes in
`q7_additional_firsthop_union.txt`. A replacement may change any subset
of the 128 edges in the two chosen directions.

| Starting family | Axis pairs tested | Faces eligible to become empty | Branching nodes | Smallest number of singleton faces permitting a deletion |
| --- | ---: | ---: | ---: | ---: |
| 180 released classes | 3,780 | 199,815 | 129 | 6 |
| 364 additional classes | 7,644 | 364,878 | 219 | 4 |

Fix directions $i$ and $j$ and identify the other five coordinates
with the 32 vertices of $Q_5$. There are four groups of moving edges,
one for each side of the $i,j$ square. A square using a single moving
direction couples exactly two sites in one group, along a $Q_5$ edge.
When both of its frozen sides are present, join those sites in the
group's conflict graph. The selected sites must form an independent
set. A square using both moving directions corresponds to one site
shared by all four groups. Its remaining condition is that at least one
group omit that site.

To prescribe an empty square, forbid all of its moving sites. Its frozen
sides must already be absent. Squares with no moving sites retain their
original edges. For each group, delete its forbidden sites and compute
a maximum independent set by bipartite matching. The sum of the four
maximum sizes bounds the possible moving-edge count from above. If the
chosen independent sets jointly fill a central square, every feasible
completion omits at least one of its four sites. Branching on these four
possibilities exhausts all completions. When the independent sets have
a sufficient surplus, deleting one site from each filled central square
and trimming to the target supplies a directly checkable completion.
The 304-edge tests all failed. Any larger completion with the same
vacant face could have been trimmed to 304 by deleting moving edges.

For every pair in both starting families, the checker also finds a
singleton square whose only retained edge is in one of the two varying
directions. Deleting that edge proves attainability of 303. In the first
released graph, for example, directions 0 and 1 allow deletion of edge
65 in axis-major order to empty face 0.

```bash
c++ -std=c++20 -O1 -Wall -Wextra -Werror q7_two_axes.cpp -o q7_two_axes
./q7_two_axes q7_orbit_masks.json
./q7_two_axes q7_additional_firsthop_union.txt --local-masks
```
