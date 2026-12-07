# E128 with four disjoint holes is impossible

The four holes partition the twelve vertices. Deleting any vertex leaves three holes and at most 96 ordinary triples at order eleven. Thus each ordinary degree is at least 32. The average is 3·128/12=32, so every ordinary degree is 32, every signed degree is 31 and every incident fork count is 22.

## Pair and row bounds

Pair deletion and the ten-point ordinary caps E(H2)≤70, E(H3)≤72 give c_ij≤6 between holes and c_ij≤8 within a hole. Put q=c−h and delta=6−q. Every delta row sums to four. Its entries are nonnegative except on the two holemates, where they are at least minus one. A source row of size d contributes at least d−1 forks on each outgoing pair. The pair fork count is 10−q−2h, hence every outgoing pair satisfies delta≥d−5+2h. A row of size at least seven would have total delta at least d(d−5)−2>4. Thus all rows have size at most six.

## Codegree eight branch

Suppose two holemates a,b have ordinary codegree eight. Delete both. The resulting E72/H3 ten-point parent has three disjoint holes and one isolated vertex z, their former holemate. Restoring a without b yields an E96/H3 eleven-point template; a is isolated with ordinary degree 24. Its new link degree at each old supported vertex is at most six. At z it is at most eight. Each old supported vertex has partial ordinary degree at least 26, and z has partial degree at least 24. All outgoing rows have size at most six.

The E72 ordinary roster has 1,454 parents and the complete native directed census has 3,989 assignments. Reconstructing all triples selects exactly 2,299 assignments with disjoint holes. The full input and independent completeness receipt are inherited from tree 8716f58e42b84f5b24dbe5f7b17433af47b0425e.

For an incoming set I and disjoint outgoing set O at the new point, the 21 new forks are the sum of old row sizes over I plus C(|O|,2). The primary mask search finds 3,022 degree-compatible partial children and none is tetrahedron-free. The independent search visits all 135,753,651 disjoint I/O assignments and retains 8,954,605 with the required fork count. It reconstructs every one of the same 3,022 children from its eleven outgoing rows, directly checks all four-sets, and rejects all 3,022. Counts agree separately on all 2,299 directions.

The searches use local row cap six at every vertex and allow link degree eight at the singleton z. They do not use the stronger E127/H3 row or pair caps. Consequently same-hole codegree is at most seven. All signed pairs satisfy q≤6. Every delta row is now nonnegative. A size-six row would contribute at least six to its delta sum four, so all rows have size at most five.

## Incoming arc counts

Every blank pair outside a hole needs at least four incident forks; these are common predecessors. Indegree at most three permits blank pairs only at the two holemates. With outdegree at most five, a vertex of indegree at most three would instead have at least three blank pairs. Therefore every indegree is at least four, giving at least 48 total arcs.

If an empty row u had no blank neighbour, all eleven other vertices would send to u. Its incident fork count would be A−11≥37, exceeding 22. Add a singleton arc to an available blank neighbour. This creates no fork and preserves all ordinary triples, holes and signed degrees. Repetition removes all empty rows. This is an existential normalization within the twelve-point template.

Write n_d for the number of rows of each size. Their sum is twelve, their total fork count is sum C(d,2)n_d=88, and their total arc count is at least 48. Exactly seven histograms with d=1,…,5 satisfy these conditions.

For a vertex of degree d, let a_k count its incoming neighbours of degree k. Then C(d,2)+sum (k−1)a_k=22, the sum of a_k is between 4 and 11−d, and a_k≤n_k−1[k=d]. Across all vertices, the sum of a_k equals k·n_k. The primary signature enumerator leaves three multisets: one with [n0,…,n5]=[0,0,0,0,8,4] and two with [0,0,1,1,4,6]. Their complete integer signatures are in signatures.json.

In the first multiset four degree-five vertices have zero incoming degree-five arcs. In each of the other two, four degree-four vertices have zero incoming degree-four arcs. Each multiset therefore forces a four-set W with no internal arc and outgoing-degree sum at least sixteen.

If W has no hole, its four triples are ordinary, producing a tetrahedron. Otherwise it contains one hole and three ordinary triples. No mixed triple with two vertices in W and one outside can be a hole, since the holes partition all vertices and only one of the four is outside the contained hole. A fork through such a mixed triple can only be centred at its outside vertex y. To interrupt the three tetrahedra built on the three ordinary triples in W, y must send to at least three vertices of W. No two destinations lie together in all three triples. The eight outside vertices therefore supply at least 24 arcs into W. Only 32 cross pairs are available, so outgoing-degree sum on W is at most eight, a contradiction.

An independent labelled-vertex dynamic program enumerates the seven histograms using direct nested loops, accumulates the source-class arc totals, and tracks the number of vertices in the same degree class receiving zero arcs from that class. All seven histograms fail before any high-dimensional orientation search. With the blank-four restriction disabled, precisely the two expected histograms survive as controls.

## Case 7211 and replay

Canonical case 7211 has signatures [3,3,1,2,4,4,4,8,8,8,16,16,16]. Deleting regular vertex 2 or 3 yields signed score 124 and exactly four disjoint holes, hence this impossible twelve-point E128/H4 template.

Run `node replay-perfect.js` to repeat both extension searches and both arithmetic checks. The recorded searches ran in V8. Native Node replay and Lean kernel verification remain pending executor recovery.
