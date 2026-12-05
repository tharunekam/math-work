# Independent four-anchor reduction without Turán's theorem

Let C be a simple graph on seven vertices with at most five edges, representing the rare distance. Suppose C has no independent four-set, so every vertex cover has size at least four.

1. If any vertex meets at least three edges, select it and at most one endpoint of each of the at most two remaining edges. This covers C with at most three vertices, a contradiction.
2. If every vertex has degree at most one, the edges form a matching with at most three edges, giving a cover of size at most three. Thus some vertex v meets exactly two edges va,vb.
3. Deleting the two edges incident to v leaves at most three edges, on the six other vertices. If fewer than three remain, a cover is v plus at most two endpoints. If any two remaining edges meet, their common endpoint and an endpoint of the third edge, together with v, form a three-vertex cover. Hence the three remaining edges are a perfect matching on the six other vertices.
4. If a and b are not matched to one another, the two matching edges incident to them are different. The set consisting of a,b and one endpoint of the third matching edge covers all five edges. Therefore a and b are matched together.

It follows that C is exactly a triangle and two disjoint edges. This proof replaces the Turán equality case by a short vertex-cover argument; it is independent of the planar geometry. The geometric exclusion of the exceptional graph remains as in ../six/seven-algebraic-reduction.md. A Lean bridge from the upstream rare distance graph to these cover arguments is still needed.

Independent exhaustive check: `python3 independent_four_check.py`. All 27,896 labeled graphs with zero through five edges were examined; the only failures of the independent-four property are the 105 triangle-plus-two-edges graphs (choose three triangle vertices and one of three perfect matchings on the other four).
