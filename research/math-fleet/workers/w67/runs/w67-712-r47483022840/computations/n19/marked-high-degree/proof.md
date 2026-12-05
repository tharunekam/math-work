# Eighteen vertices of minimum degree cannot occur in a 574-edge example

Let H be a tetrahedron-free 3-graph on 19 vertices with 574 edges. Assume that its largest 18-vertex deletion has 484 edges, and that deleting any two vertices of degree 90 leaves at most 404 edges. These finite reductions are premises of this certificate. We prove that at most 17 of the vertices have degree 90. The possibility that all 19 have degree 90 contradicts the degree sum 1722. If exactly 18 do, the remaining vertex u has degree 102 by the same sum.

Write V for the remaining 18 low vertices, F for the triples of H on V, and Q for the simple graph with ab an edge when uab is in H. Then |F|=472 and |Q|=102. At each v in V, degree_F(v)+degree_Q(v)=90. For distinct a,b in V the double deletion has 574−90−90+codegree_H(a,b) edges, so codegree_F(a,b)+1_Q(ab)≤10. The sum of codegrees of v over its other 18 vertices equals 180. Its 17 low partners contribute at most 170, so degree_Q(v)≥10. The local structures (F,Q) have no old tetrahedron, and a triangle of Q cannot be a member of F.

Choose a uniformly random six-element subset U of V. Within U take all 60 rooted flags (v,{a,b}) of distinct vertices. For B={v,a,b}, set its type t=6·1_F(vab)+3·1_Q(ab)+1_Q(va)+1_Q(vb). It is invariant under interchanging a and b. Conditional on containing a prescribed flag B in V, U contains three uniformly selected vertices out of the other 15. An old edge or triple e with j vertices outside B is present with probability binom(3,j)/binom(15,j). Thus counting occurrences e in U weighted by c_j=1,5,35,455 for j=0,1,2,3 gives an unbiased estimate of the corresponding full count. This applies to incidence sums about v or ab as well.

At each flag form five local features:
1. Weighted count of all F triples minus 472.
2. Weighted count of all Q edges minus 102.
3. Weighted count of all F triples and Q edges containing v minus 90.
4. 10 minus the Q indicator at ab and the weighted count of F triples containing ab.
5. Weighted count of all Q edges containing v minus 10.

Read the 60 integers in weights4.txt in five consecutive blocks of 12, with zero-based position t in each block. The score of U sums the applicable weighted features over all its rooted flags. For any prescribed global flag, t is fixed under all completions of the 6-set. Its first three feature expectations vanish, and its last two feature expectations are nonnegative, with all 24 corresponding multipliers nonnegative. Every flag has the same inclusion probability in U; linearity of expectation gives expected score at least zero.

Two independent exact integer enumerations of the permitted six-vertex pairs (F,Q) instead give the maximum score −4150. The first quotients old triples by the 720 vertex permutations and exhausts graphs Q. It checks 13,051,375 cases and emits an empty counterexample file. The second quotients Q first (156 ordinary graph classes), computes the local score as a quadratic function of the 20 triple indicators using vertex-subset bitsets, and checks 31,084,742 representatives of 6,328,684,392 labeled pairs. It records the maximum for each graph orbit and found exactly six labeled maximizers. The contradiction proves the asserted degree-profile exclusion. This is a native finite certificate relative to the given double-deletion reduction.
