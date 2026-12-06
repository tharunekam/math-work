# Sharp orders of square-free graphs containing an eight-cycle

Assume a simple finite graph has minimum degree two and all but at most k vertices have degree at least three, where k is 0, 1, or 2. If it contains an eight-cycle and no four-cycle, its smallest possible order is 10−k.

| Allowed degree-two vertices | Minimum order | Extremizer |
| --- | --- | --- |
| 0 | 10 | Petersen graph |
| 1 | 9 | Add a new vertex joined to both degree-two vertices of the eight-vertex graph |
| 2 | 8 | Subdivide two matching edges of a triangular prism once each |

## Lower bounds

An eight-cycle uses eight distinct vertices. In a square-free graph, for a fixed vertex v, the sets N(u) with v removed, as u ranges over N(v), are disjoint. Their combined sizes are bounded by n−1.

For order eight and at most one degree-two vertex, a vertex of degree d≥5 would require at least 2d−1 second steps ending at distinct vertices, more than seven. If d=4 then equality holds. Exactly one neighbor is exceptional and all three others have degree three. All seven vertices distinct from v are reached on the second step exactly once. The four neighbors of v therefore form a matching, and each of the three outside vertices has exactly one edge into these four. All three outside vertices have degree at least three, so they form a triangle. Take the matched pair with two ordinary endpoints. Its two outward edges reach distinct vertices of that triangle, giving a four-cycle.

In the remaining case all degrees are at most three. Parity of the degree sum forces degree three everywhere. In a square-free cubic graph triangles are vertex-disjoint. Two triangles sharing an edge give a four-cycle, while sharing just a vertex requires four neighbors. Thus at most two triangles exist. The eight vertices provide 24 unordered neighbor-pairs. Square-freeness permits each pair to be counted at most once. The graph has 16 nonedges, and at most six edges lie on triangles, giving capacity only 22.

For order nine and minimum degree three, some vertex has degree at least four by parity. The same two-step count forces degree exactly four, all neighbors of degree exactly three, and all eight other vertices reached exactly once. Each of the four vertices outside its closed neighborhood has precisely one edge into the neighborhood and hence at least two edges among the other three outside vertices. A simple four-vertex graph of minimum degree two contains a four-cycle. Indeed if a longest cycle has length three, the fourth vertex has two neighbors on that triangle and yields a four-cycle.

## Finite reproduction

The independent positive-edge case search starts with a labelled eight-cycle. At order eight it distinguishes all eight possible marks, and at order nine it enforces minimum degree three everywhere. Its 102 rows cover 556 missing-neighbor choices. Of these, 463 close an explicit four-cycle and 93 return to an earlier row whose required edges are contained in the extension. The replay checks the whole root, the quota at each pivot, and the edges and index of every action. The source file SmallSquareKernel.lean proves the semantic transfer; SmallSquareTables.lean contains the concrete rows. EightByException.lean states the common lower bound and the explicit extremizers. The original checker exit and axiom list are tracked separately.
