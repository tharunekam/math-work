# A pentahedron and its ten companion planes occupy at least 71 points

Let five planes in a hypothetical 133-point geometry form a pentahedron. Its ten triple intersections are distinct, and each pair of planes meets in the line consisting of its three triple intersections. The five planes cover 45 points. They and the ten associated companion planes cover at least **71** points. The argument applies to arbitrary mixtures of the two Steiner triple systems of order 13.

The [previous 69-point result](pentahedron-sixtynine.md) proves that at least 24 points lie outside the five originals, describes their possible companion memberships, and gives the [complete support enumerator](pentahedron-exterior-supports.cjs). Impose its four-companion restriction at each original plane index. The remaining membership lists have the following orbit sizes under relabeling the original five indices.

| Exterior points | Labelled lists | Sizes of orbits, in enumeration order |
|---:|---:|---|
| 24 | 855 | 120, 120, 60, 60, 60, 120, 60, 120, 60, 60, 15 |
| 25 | 40 | 20, 20 |

## Local triples of companion planes

Label the ten companions by the lexicographically ordered edges of the complete graph on the five original indices. Each companion has seven prescribed core points and six exterior points. In a companion of the type used here, the six exterior points lie in three disjoint pairs, each joined by one of the three complementary core edge points. Take three such companions through a common graph vertex and require each of their pairwise intersections to include two exterior points.

The five originals and these three companions cover 57 points. The [coordinate and incidence check](pentahedron-tight-triples.cjs) constructs an explicit injection of the reference 57-point structure, identifies each of its eight plane point sets, and checks each of its 36 prescribed lines in the target. The [534 short implications](pentahedron-triangle-equality-traces.json) for the twenty-triangle layout still hold with just these eight plane sets. Each implication closes a three-point seed to a point outside the plane which its closure must generate.

A companion in this local model admits 640 full, labelled STS(13) tables. After the independent exchanges of the two points in each common pair are fixed, 474 of the 4,096,000 triple choices survive the implications. Expanding the six pair exchanges leaves 30,336 of the original 262,144,000 choices. For each triple in the target the verifier transports this same list, permuting the three complementary coordinates and checking the reference embedding. Whenever two triples have common companions, discard a row that has no matching row on those companions in the other list. Iterate this deletion until the lists stabilize or one becomes empty.

Number the eleven 24-point orbits from zero, in enumerator order. This test excludes orbits 0, 1, 3, 5, 6, 7, and 8. In orbit 2, two surviving relations on three companions match in just 1,792 assignments on their four distinct companions. Every assignment forces a forbidden three-point hull. In orbit 4 the pair projections on companions 0, 2, 6, and 9 give 64,512 candidate assignments. Known-product closure eliminates all but 512. Imposing the triple relation on 0, 1, and 2 extends these to 2,048 assignments of five companions. Every extension fails the same hull test.

## Four remaining orbits

For the other two 24-point orbits and both 25-point orbits, regenerate every admissible STS(13) table directly on the selected companions. Remove a table on one companion when every still-available table on a second companion forces a forbidden hull. Three-point hulls also exclude every choice in the three surviving domains displayed below. All seeds and products are calculated by the [closure checker](pentahedron-sparse-table-check.cjs).

| Exterior points | Orbit | Three physical companions | Remaining domain sizes | Combinations excluded |
|---:|---:|---|---|---:|
| 24 | 9 | 7, 8, 9 | 14, 14, 14 | 2,744 |
| 24 | 10 | 4, 5, 7 | 6, 6, 6 | 216 |
| 25 | 0 | 7, 8, 9 | 14, 14, 14 | 2,744 |
| 25 | 1 | 7, 8, 9 | 55, 55, 26 | 78,650 |

A three-point seed is impossible if its known Steiner products force more than thirteen points, or force four points in a prescribed plane and one point outside it. Four points inside a plane contain a noncollinear triple, and that triple generates the whole plane. Each table replacement fills all 78 unordered pairs of its companion. Distinct companions overlap in a common line or one point, so replacements agree on every shared entry.

Run `node pentahedron-seventyone.cjs` from this directory. The [entry point](pentahedron-seventyone.cjs) regenerates the incidence orbits and table relations, checks the embeddings and traces, and recomputes every final hull. The [earlier triangle entry point](pentahedron-triangle-equality.cjs) continues to check its original four-companion assertion when run directly.
