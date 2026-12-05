# The six-cube with a prescribed empty square

Among square-free subgraphs of \(Q_6\) omitting all four sides of a
prescribed coordinate square, the maximum edge count is **131**. The
unrestricted maximum is **132**, and each graph attaining it meets
every coordinate square. A permutation of coordinates and a
translation carry any prescribed square to the one through vertex
zero in directions zero and one.

Harborth and Nienborg established the unrestricted value of 132.
The finite computation below also recovers that value. Zhou, Ma,
Yang, Ren, Yang and Li use other constraints on six-dimensional faces
in their seven-dimensional extremal calculation.
[Harborth and Nienborg, *Maximum number of edges in a six-cube without four-cycles* (1994)](https://www.researchgate.net/publication/244468901_Maximum_number_of_edges_in_a_six-cube_without_four-cycles).
[Zhou et al., §3](https://arxiv.org/html/2611.27284v2).

## Choosing the split direction

For an upper bound it suffices to test exactly \(T=132\) edges in the
prescribed-empty problem and \(T=133\) in the unrestricted problem.
Deleting edges from a larger example preserves square-freeness and
any prescribed empty square. Choose a direction with the fewest
edges. Write \(r\) for its edge count, \(A,B\) for the two \(Q_5\)
facets, and \(a,b\) for their sizes. Then
\[
 r=T-a-b\le\lfloor T/6\rfloor,\qquad
 a+b\ge\lceil 5T/6\rceil,\qquad
 d_j(A)+d_j(B)\ge r
\]
for every horizontal direction \(j\). Here \(d_j\) counts retained
edges along direction \(j\). The independent five-dimensional bound
of 56 is documented by *q5_unrestricted_exact.py*. Thus for 132
edges the possible sorted pairs are \((54,56),(55,55),(55,56),(56,56)\).
For 133 edges only \((55,56),(56,56)\) survive.

The complete facet catalogue at sizes 54, 55 and 56 contains,
respectively, 39,747, 546 and 11 cube-isomorphism classes.
*q5_dense_orbits.cpp* generates them by joining square-free
four-dimensional facets along a least direction. It enumerates every
independent set of possible crossing sites, normalizes by translations
and coordinate permutations, and records orbit sizes. Its completeness
argument and independent orbit checks are in *q5_dense_orbits.md*.
At size 54 alone the representatives cover 150,437,760 labelled
graphs, so normalization materially reduces the pair search.

Fix a representative of the smaller facet and place every distinct
isometric copy of the larger facet against it. This enumerates all
relative placements since a common isometry preserves rung choices
and square occupancies. When the sizes agree it suffices to take the
two orbit indices in increasing order, because the facets may be
interchanged. Grouping matching direction-degree profiles implements
the five inequalities \(d_j(A)+d_j(B)\ge r\) before the matching
tests. Every enumerated row in the table below is a count of relative
placements in this search, which can represent the same six-cube
graph multiple times.

## Completing the crossing edges

The 32 vertical edges, one at each \(Q_5\) site, are called rungs.
If \(R\) is their site set, the completion is square-free precisely
when \(R\) is independent in \(J=A\cap B\). Indeed a transverse
square is full precisely when its two horizontal sides are an edge
\(uv\in J\) and both \(u,v\) belong to \(R\). Inside each facet
square-freeness is already known.

The site graph \(J\) is bipartite by vertex parity. For any set
\(S\) of permitted sites the maximum possible number of rungs is
\(|S|-\nu(J[S])\), by the bipartite matching theorem, where \(\nu\)
denotes the maximum matching size. An augmenting-path search either
finds a matching bigger than \(|S|-r\), which already excludes the
placement, or finishes with a maximum matching. The associated
minimum vertex cover gives an independent set when one exists.
Any independent set of at least \(r\) sites can be trimmed to size
\(r\).

First test \(S=V(Q_5)\). For a feasible placement with an empty
square inside \(A\) or \(B\), adding rungs preserves that square.
When both facets meet every square, an empty transverse face requires
a base edge \(uv\) missing in both facets and rungs absent at both
endpoints. For each such base edge repeat the test with
\(S=V(Q_5)\setminus\{u,v\}\). These cases exhaust the possible
orientations of an empty face.

| Target | Facet sizes | Degree-compatible placements | Feasible rung sets exist | Feasible with an empty facet square | Forced two-site tests |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 132 | 54 + 56 | 2,102,624 | 57 | 0 | 228 |
| 132 | 55 + 55 | 4,631,072 | 84 | 0 | 424 |
| 132 | 55 + 56 | 2,139,904 | 137 | 0 | 663 |
| 132 | 56 + 56 | 34,912 | 186 | 0 | 992 |
| 133 | 55 + 56 | 148,736 | 0 | — | — |
| 133 | 56 + 56 | 8,256 | 0 | — | — |

Every forced two-site test at 132 was infeasible. Hence 132 edges
cannot coexist with an empty square. At 133 there was no feasible
rung set even before prescribing emptiness.

## Attaining both bounds

With axes and vertices numbered from zero, concatenate six 32-bit
edge blocks into a 192-bit integer. Bit \(32i+s\) records the
edge of direction \(i\) at the endpoint with its \(i\)-th bit zero
whose remaining bits encode \(s\).

| Edge count | Hex mask | Counts of faces with 0, 1, 2, 3, 4 present sides |
| ---: | --- | --- |
| 132 | `ef9669bfef6996bfef9669bf3ddedee55ee7e77cc77d7dda` | 0, 12, 36, 192, 0 |
| 131 | `ef9669bfef6996bfef9669bf3ddedee55ee7e77cc77d7dd8` | 1, 11, 40, 188, 0 |

The 132-edge mask comes from the facet with coordinate 1 fixed to 1
in the first graph of *q7_orbit_masks.json*. Delete bit 1, the edge
between vertices 2 and 3, to obtain the other mask. Its unique empty
square has vertices \(0,1,2,3\). The six directional counts of the
131-edge witness are \(21,22,22,22,22,22\).

## Verification

*q6_dense_merge.cpp* runs the exhaustive upper-bound searches and
checks its matching subroutine against exhaustive independent-set
search on every edge subgraph of \(Q_3\), both on all sites and after
forbidding the endpoints of each edge. *q6_span_witness.py*
independently verifies the 131-edge lower bound by literal cube-edge
and face enumeration, and checks the facet criteria on all 4,096
three-cube edge masks. *Q6Witness.lean* states the two witness edge
counts, their full face histograms, the prescribed empty square and
the endpoint symmetry of the encoding. The pending pinned kernel check covers
the explicit witnesses. The exhaustive upper bounds use the catalogue
and C++ matching computation.

```bash
g++ -std=c++20 -O3 q5_dense_orbits.cpp -o q5_dense_orbits
./q5_dense_orbits 54 > q5_dense_reps.txt
python3 check_q5_dense_catalog.py q5_dense_reps.txt
g++ -std=c++17 -O3 q6_dense_merge.cpp -o q6_dense_merge
./q6_dense_merge --self-test
./q6_dense_merge q5_dense_reps.txt
./q6_dense_merge q5_dense_reps.txt --unrestricted-133
python3 q6_span_witness.py
```
