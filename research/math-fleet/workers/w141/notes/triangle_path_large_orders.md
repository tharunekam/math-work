# The triangle-covered case in orders 18, 19 and 20

Assume a simple four-regular graph G contains neither a four-cycle nor an eight-cycle, and every vertex belongs to a triangle. Use the triangle intersection graph K, its order T, its size E, and the private-vertex count s from triangle_path_orders.md. The identities are 3T = 2n − s and E = n − s. A triangle A of degree k in K has exactly 3 − k private vertices. Each has two edges outside triangles. Each such edge leads to a different triangle, by the one-edge-per-pair argument. Thus A must have exactly 6 − 2k distinct destinations for these edges. Within its own component only destinations at distance at least seven are possible.

**One destination per small component.** Suppose edges outside triangles go from A to B and from A to C, with B,C distinct in a separate component from A. Set d = dist(B,C). The shortest triangle path in that component joins the two private endpoints there with any length from d+1 through 2d+2. If the two ends in A coincide, closing through the two outside edges gives lengths d+3 through 2d+4. For d=1 this includes four, and for 2 ≤ d ≤ 4 it includes eight. If the ends in A are distinct, one or two edges join them inside A. Closing now yields lengths d+4 through 2d+6, which include eight for 1 ≤ d ≤ 4. Thus A sends at most one edge into any other component of diameter at most four.

**Small graph bound.** A graph on at most eleven vertices with no cycle shorter than nine has at most as many edges as vertices. Indeed, in any component containing a cycle, take a shortest such cycle C. Its length g lies between nine and eleven, it has no chord, and at most two vertices of the graph lie outside it. The outside vertices form a forest. Each of its components can have at most one edge into C. Two attachment edges would give a route of length at most three, with interior outside C. If it returned to a single vertex of C it would be a short cycle by itself. Otherwise, joining it to the shorter arc of C gives a cycle of length at most 3 + 5 = 8. Hence such a component of the entire graph is unicyclic. All remaining components are trees or unicyclic as well.

In the table, the case s=0 is excluded by the cubic line-graph argument. The positive s are at least five, satisfy s ≤ n, and are congruent to 2n modulo three. These constraints give exactly the rows below. A forest on T vertices and E edges has T − E components. In any nontrivial tree one may choose a leaf. Its four required destinations are distinct.

| n | s | T | E | Contradiction |
|---|---|---|---|---|
| 18 | 6 | 10 | 12 | More edges than vertices in the small graph bound. |
| 18 | 9 | 9 | 9 | The graph is a nine-cycle. Its diameter is four, so it has no permissible destination. |
| 18 | 12 | 8 | 6 | Two trees. A leaf of the larger tree has no internal destination, since it contains at most seven vertices. The other tree has at most four vertices and provides at most one. |
| 18 | 15 | 7 | 3 | Four trees, all of diameter at most three. A leaf of a nontrivial tree can use at most the three other components. |
| 18 | 18 | 6 | 0 | Each isolated triangle requires six distinct destinations, but has only five possible others. |
| 19 | 5 | 11 | 14 | More edges than vertices in the small graph bound. |
| 19 | 8 | 10 | 11 | More edges than vertices in the small graph bound. |
| 19 | 11 | 9 | 8 | A tree on nine vertices. From a leaf at most two vertices are at distance at least seven, since any path reaching that distance already uses seven vertices through distance six. |
| 19 | 14 | 8 | 5 | Three trees. The largest contains at most six vertices. A leaf there has no internal destination, and each smaller component has at most four vertices, giving at most two destinations. |
| 19 | 17 | 7 | 2 | Five trees. Some triangle is isolated; the four other components each have diameter at most two. |
| 20 | 7 | 11 | 13 | More edges than vertices in the small graph bound. |
| 20 | 10 | 10 | 10 | There is a cycle. A ten-cycle uses every vertex, and the only other possibility is a nine-cycle with one pendant vertex. Both graphs are connected and have diameter at most five, ruling out all outside edges. |
| 20 | 13 | 9 | 7 | Two trees. A leaf of the larger tree has at most one internal destination since that tree has at most eight vertices. The smaller has at most four vertices and supplies at most one further destination. |
| 20 | 16 | 8 | 4 | Four trees of diameter at most four. A leaf can draw at most one destination from each of the three other components. |
| 20 | 19 | 7 | 1 | Six trees. An isolated triangle requires six destinations; the five other components have diameter at most one. |

Combining this table with the smaller orders gives a mathematical exclusion throughout 13 to 20 whenever every vertex is in a triangle. The separate radius-two argument covers graphs with a triangle-free vertex.
