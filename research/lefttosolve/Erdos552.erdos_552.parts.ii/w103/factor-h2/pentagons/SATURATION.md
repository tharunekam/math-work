# Uniform bound on available edges

Fix c and let a quadrilateral-free simple k-regular graph have N vertices, where N<(k+c+3)². If k>(c+3)²+(2c+8)², each vertex u has at most 2c+7 nonneighbors w such that adding uw leaves the graph quadrilateral-free. These nonedges are tested individually in the original graph. Vertices at distance two can be candidates when the new edge closes a triangle.

For fixed u let D(u) be the vertices different from u without a common neighbor with u. The two-step walks from u with different intermediate vertices have distinct noninitial endpoints. Thus |D(u)|=N−1−k(k−1). A missing edge uw closes a quadrilateral precisely when an existing three-edge path connects u and w. For any candidate w, every neighbor of w lies in D(u).

For t distinct candidate endpoints their neighborhoods have tk incidences and any two neighborhoods meet in at most one vertex. Their union is contained in D(u). Consequently

    2tk ≤ 2|D(u)| + t(t−1).

The order upper bound gives |D(u)|≤(2c+7)k+(c+3)². Substituting t=2c+8 contradicts the assumed lower bound on k. It follows in particular that the graph has at most N(2c+7)/2 candidate nonedges in total and that every maximal quadrilateral-free spanning extension chooses edges from this sparse set.

FarVertices.lean proves the finite packing inequality, the exact defect count and the bound on the number of candidates. AddEdge.lean constructs the extended undirected graph and proves the three-edge criterion, including the possibility of closing a triangle. SaturationBand.lean combines them to count the actual available single-edge insertions. The prior EdgePentagons.lean module supplies the graph type and one count of two-step endpoints. The Lean proofs use adjacency symmetry, looplessness, uniqueness of common neighbors, finite enumeration and regularity. They apply throughout the missing-order band. They leave open which orders exclude all such regular graphs.
