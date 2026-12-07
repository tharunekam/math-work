# A maximal ternary arc forced by the saturated disjoint-plane count

In the equality case of the [rooted spectral theorem](equality.md) in which all 312 line-neighbor pencils have a nonsingular local deleted-line matrix, fix an exterior point. The 66 directions there have a 13-point section S and a disjoint 14-hyperoval H. Of the 143 six-point blocks, the 26 that meet S in three avoid H, the 91 that meet S in one meet H in two, and the remaining 26 avoid both. The union A of S and H is therefore a 27-point maximal 3-arc: each block meets it in zero or three points. Its 117 three-point secants form a Steiner triple system on 27 points, containing the section as a subsystem. For each s in S the seven corresponding mixed triples give a perfect matching of H. The thirteen perfect matchings partition all pairs of H.

Each of the 39 directions outside A lies on nine secants. Their triples in A partition all 27 points. Each such parallel class contains two section lines and seven mixed triples, because covering the fourteen points in H requires seven mixed triples. Each triple of A occurs on exactly three of the 39 parallel classes, one for each exterior direction on its six-block. Distinct parallel classes share at most one triple, since their indexing exterior points lie together on a unique block. In particular, the pairs of disjoint section lines appearing in these 39 classes give a simple cubic graph on the 26 section lines. Every section line belongs to exactly three pairs.

There is a converse construction for the local direction design. Start with any Steiner triple system on 27 points, and 39 parallel classes in which every triple occurs three times and distinct classes meet in at most one triple. Label each class by an exterior point. To each triple adjoin its three class labels to form a six-point block. For any class, its nine triples identify eighteen distinct neighboring classes. Thus the graph on 39 classes whose pairs share no triple is 20-regular. If its edges can be partitioned into copies of the complete graph on six vertices, adjoin those cliques as blocks. There are 26 of them. A pair of old points is covered by its own triple, a mixed pair by the unique triple of the specified class through the old point, and two exterior points by their shared triple or their unique clique. This gives a 2-(66,6,1) with the specified maximal 3-arc. An internal 13-point subsystem then gives exactly the section and binary hyperoval above: the other fourteen points form its complement in the arc, and every noninternal arc triple has exactly one subsystem point.

## The six explicit direction designs

For an indicator vector of a 27-set to have block sum zero over the field of three elements, its block intersections must be 0, 3 or 6. Replication and pair counts yield n₃+2n₆=117 and 3n₃+15n₆=351, forcing n₆=0. Thus these indicator vectors enumerate all maximal 3-arcs of size 27. The [checker](split-arcs.mjs) performs ternary Gaussian elimination on each literal block incidence matrix, enumerates all kernel vectors, and develops each qualifying arc's 117 triples.

| Direction design | Ternary rank | 27-arcs | Pasches per arc | Noncollinear triples generating 9 points | Noncollinear triples generating 27 points |
| --- | ---: | ---: | ---: | ---: | ---: |
| Zagreb 1 | 56 | 13 | 0 | 936 | 1,872 |
| Zagreb 2 | 56 | 13 | 0 | 2,808 | 0 |
| Zagreb 3 | 56 | 13 | 0 | 2,808 | 0 |
| BHR | 65 | 0 | — | — | — |
| W247 A4 | 65 | 0 | — | — | — |
| W247 V4 | 65 | 0 | — | — | — |

All 39 maximal 3-arcs in the Zagreb tables yield anti-Pasch triple systems. Both Steiner triple systems on 13 points contain Pasches. None of the 39 can therefore supply the split maximal 3-arc required by spectral saturation. This gives a separate calibration on the six tabulated models alongside the [binary-code check](../disjoint-plane-midpoint-flags/). The characterization and cubic-graph restriction apply to arbitrary direction designs.

Run `node split-arcs.mjs` from this directory for the full ternary dual weight distributions, indicator enumerators, and three-generator closure statistics. The literal inputs and their four historical catalogue sources are documented in the [six-design reconstruction](../direction-design-reconstruction/README.md).
