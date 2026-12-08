# Every candidate has zero deficit at every vertex

Consider a four-clique-free graph on 24 vertices with no independent set of five, with all degrees equal to ten and all vertices in exactly fifteen triangles. Choose a vertex v, write A_v for its ten neighbors and B_v for its thirteen nonneighbors, and set

    f(A_v) = sum over u in A_v of (degree_Av(u) - 3)^2,
    D_v = 2 t(B_v) - 30 - f(A_v).

Here t counts triangles. This finite reduction proves D_v=0 at all 24 vertices.

For an edge e write lambda_e for its number of common neighbors. There are 120 edges and 120 triangles, and the sum of lambda_e over edges is 360. For a triangle T, the three vertex neighborhoods outside T have eight vertices each. Their pair intersections have sizes lambda_e−1 for its three edges, and the triple intersection is empty by the four-clique hypothesis. Hence the number of vertices anticomplete to T is the sum of its three edge codegrees minus six. Summing over all triangles gives sum_v t(B_v)=sum_e lambda_e^2−720. On the other hand sum_v f(A_v)=2 sum_e (lambda_e−3)^2=2 sum_e lambda_e^2−2160. Consequently sum_v D_v=0.

The complete, labeled-order-stable catalogues have 86 neighborhoods and 6,339 antineighborhoods. They have exactly 352 negative pointed pairs, one of deficit −4 and 351 of deficit −2. The sole −4 pair (44,4430) has a complete unrestricted exclusion. Seven −2 pairs have an 18-triangle antineighborhood, all B4430. The A indices are 3, 9, 12, 40, 64, 70 and 78. Their unrestricted physical searches are complete, with the final A40 closure at 071afc1c9e00d940a8fb3f921f506fb45545b04b.

Every other negative pair has A44 and an antineighborhood containing 19 triangles. Suppose that some vertex is negative. In A44 exactly one vertex has internal degree one; the corresponding incident edge has codegree one. Every possible A has at most one vertex of degree one, so all such edges form a matching. The edges meeting negative vertices together cover all negative vertices. Some one of these edges has total deficit at most zero, since otherwise the matching would contribute positively and every uncovered vertex would contribute nonnegatively. Orient it from a negative vertex v to u. The deficit at v is −2 and D_u≤2.

The opposite antineighborhood B_u has at most 21 triangles because every candidate neighborhood has f≤10. When it has 20 triangles the opposite neighborhood requires f≥8, and when it has 21 it requires f=10. This separates the three original matching catalogue indices. Each includes all physically labeled ways that the unconstrained R×W block of the antineighborhood B_u can occur; the code reconstructs all remaining row and column choices and checks the complete graph. Details and exact variance comparisons are in MatchedNegativeEdges.md.

Order the 344 possibilities for the 19-triangle B_v by the number of admissible eight-site choices and then by the zero-based catalogue index. The first 95 admit no completion even without a restriction on the other endpoint. The three-group matching search excludes the remaining 249 choices. The coverage verifier independently constructs the ordering, checks the stronger first 95 by their actual B indices, and marks each of the 249 subsequent roots exactly once. Thus the oriented edge just proved necessary cannot exist. All deficits are nonnegative, and their zero sum forces every one to vanish.

As consequences, t(B_v) is 18, 19 or 20, and f(A_v) is respectively 6, 8 or 10. Only the equality branch of the registered statement remains. This is an independent finite reduction in the setting of the earlier classical (4,5)-graph census of Angeltveit and McKay (arXiv 1703.08768). The ordinary numerical verification supplies no Lean stock verdict or credited submission.

For a coverage replay run `node verify-negative-cover.cjs`. For a fresh physical matching search run `node verify-ordered-matching.cjs 0 344`. It also accepts arbitrary disjoint half-open subranges. The original unrestricted search drivers and the seven exceptional row receipts are retained alongside them. The two forty-root tranches carry aggregate counters; the ordered driver recomputes individual rows for those ranges.
