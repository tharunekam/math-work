# Six-hole near equality reduces to six marked incidence types

Suppose a thirteen-point template has ordinary count 167, hole count six and signed score F=161. Define T=E−2H. This candidate has T=155. Assume the hereditary bounds T12≤120, T11≤90 and T10≤66. The signed degrees are r_i=37+s_i for nonnegative integers with sum s_i=2, by the twelve-point signed-score bound 124.

Write t_i=r_i−h_i for the T degree of vertex i and sigma_i=t_i−35. Since deleting i leaves T at most 120, sigma_i≥0. The sum of t_i is 3·155, so the sum of sigma_i is ten. At least three vertices therefore have sigma zero. Call their set Z.

For i in Z, deleting i leaves T=120 on twelve vertices. Its twelve eleven-point deletion scores sum to 9·120=1080, exactly twelve times the eleven-point bound 90. Each is therefore 90. With p_ij=c_ij−2h_ij this gives p_ij=t_j−30=5+sigma_j for every j unequal to i.

For distinct i,j in Z and any other k, inclusion-exclusion for the ten-point restriction gives
T(V minus {i,j,k})=65+sigma_k−w_ijk,
where w is 1 on an ordinary triple, 0 on a fork and −2 on a hole. Consequently w_ijk≥sigma_k−1. Taking two vertices of Z different from k proves sigma_k≤2 for every k. A hole cannot contain two vertices of Z.

If m and b count vertices with sigma zero and two, the sum of the thirteen sigma values gives m=b+3. Every i in Z has h_i=2+s_i. Since each of the six holes contains at most one such vertex, 2m≤6. Thus m=3, b=0, all tight vertices are regular and every other vertex has sigma one. Exactly one tight vertex belongs to each hole, and each tight vertex belongs to exactly two holes.

Every outsider has h=1+s. For a pair joining a tight vertex i to an outsider j, the pair fork count is 11−p_ij−3h_ij=5−3h_ij. Nonnegativity forces h_ij≤1.

## Complete marked incidence classification

Remove the three tight vertices. Each hole becomes an edge joining two distinct outsiders. Colour this edge with the identity of its tight vertex. There are ten outsiders, six edges and three colours used twice each. Both edges of each colour are disjoint. Every outsider has degree at least one. Either one vertex has degree three and the other nine degree one, or two have degree two and the other eight degree one.

In the first case the edge multigraph is a three-leaf star and three isolated edges. In the second case it is a four-vertex path and three isolated edges, two three-vertex paths and two isolated edges, or a doubled edge and four isolated edges. These exhaust the possibilities according to whether the two degree-two vertices have one, zero or two common edges.

The first generator colours every edge of each of these four multigraphs and removes equivalences by permuting the six holes while preserving exceptional-vertex marks. It finds respectively 36, 54, 60 and 72 proper labelled colourings, yielding one, two, two and one canonical marked types.

The independent generator assigns incidence masks to the ten outsiders directly. Each of six hole slots has capacity two, each outsider meets a given tight colour at most once, and the outsider degrees have the required partition. It removes equivalent assignments without using the four-family graph list and recovers exactly the same six canonical signature strings.

The field near_equality_index enumerates only the six records of this packet. A signature bit h marks incidence with hole h. The first special_count vertices are exceptional and sorted within that class; the remaining signatures are sorted separately. These indices are distinct from the indices of the earlier full six-hole census.

## Further row restriction

All outgoing rows have size at most seven by the analytic eight-row exclusion at tree 1963480e0bbd5c788e66b8c05b79e6cd75c993a3. A tight vertex with row size seven would need six forks through every outgoing pair. Its pairs with outsiders have at most five forks, leaving only two possible destinations.

For an outsider x, all three pairs to Z have at most five forks. A row of size seven therefore has no tight destination and sources twenty-one forks avoiding Z. The total incident fork count at x is 27−3s_x, leaving at most 6−3s_x additional forks. But the sum of its three tight-pair fork counts is 15−3h_x=12−3s_x. At most three overlaps can occur, one for each pair of tight vertices. Hence at least 9−3s_x forks at x meet Z, a contradiction. Every row has size at most six.

The three-tight-vertex deletion has ten outsiders, no holes and ordinary count 65 minus the ordinary indicator of the tight triple. Indeed each tight vertex has ordinary degree 39 and every tight-tight pair ordinary codegree five. Each outsider has ordinary degree 18 plus the number of ordinary triples containing it and two tight vertices.

Run node replay.js for both complete incidence enumerations. The upstream theorem and the general six-hole exclusion are separate from this incidence reduction.
