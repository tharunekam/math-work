# Ball growth near a degree-two vertex

In the uniform remaining case of the registered graph problem, let (a,b) be the two nonadjacent vertices of degree two. Every other vertex has degree at least three, each neighbor of (a) or (b) has degree exactly three, and adjacent vertices cannot both have degree at least four. Suppose the graph contains neither a four-cycle nor an eight-cycle.

The local calculation starts with the two neighbors of (a). It treats their adjacency as two separate cases. If the other mark is at distance at least (r), every vertex at distance less than (r), except (a), has degree at least three. Its neighbors all lie in the closed ball of radius (r). During the search each named vertex has a known walk from (a) of length at most (r). An interior pivot must have a known walk of length strictly less than (r), so all its actual neighbors still belong to that same ball.

Choose enough new neighbors to meet the pivot's minimum degree. Enumerate every possible subset of available old names, and give previously unnamed neighbors consecutive fresh names. A missing edge whose endpoints are already connected by a simple path of length three or seven would close a forbidden cycle. A saturated neighbor of the root, or of a known vertex of degree at least four, cannot accept an additional edge after it already has three distinct neighbors. The second case also excludes an edge between the two root neighbors. These exclusions keep every actual realization represented by a child.

The JavaScript and independent Python traversals give these lower bounds. A numerical witness at the stated size shows sharpness for the local positive-edge model, where outermost vertices have no minimum-degree requirement.

| Radius | Root on a triangle | Root outside triangles |
| --- | ---: | ---: |
| 3 | 8 | 9 |
| 4 | 11 | 12 |
| 5 | 15 | 16 |
| 6 | 19 | 19 |

At radius four, the impossibility checks one below the two bounds use 33 and 117 partial graphs. At radius six both cap-18 checks terminate, after 2,689 and 15,596 partial graphs. The full Python traversal records every original visit and its SHA-256 digest. The two implementations use different child orders. They return different sharp witnesses in some cases.

A pair at distance at least nine would give two disjoint radius-four balls with at least 22 vertices between them. A pair at distance at least eight would give disjoint balls of radii six and one, containing at least 19 and 3 vertices. Both implications contradict the registered order bound of 21. The Lean source expresses the finite ball packing and retains the local cardinality premises explicitly. The finite enumeration still needs an ambient-graph soundness proof and an ordinary-kernel receipt before it can discharge those premises.
