# Neighborhood traces on five columns

The link-graph argument for Erdős 500 H2 uses two forbidden induced graphs. One consists of two disjoint edges. The other consists of a four-clique and two nonadjacent vertices whose neighbors on the clique are complementary pairs. A symmetric Boolean adjacency relation avoiding both has neighborhood VC dimension at most four.

Suppose five columns are shattered. A nonedge (i,j) and a disjoint edge (k,l) cannot occur together. Take rows whose traces on the five columns are the singletons (i) and (j). If those two rows are nonadjacent, they and (i,j) form a forbidden matching. If they are adjacent, they and (k,l) form one. Thus disjoint pairs of columns always have the same adjacency bit. Two pairs that share a column are both disjoint from the pair of columns outside their union. All ten adjacency bits are therefore equal.

* If the columns are independent, take rows for the traces 02, 03, 12 and 13. Every two of these traces are incomparable. Two nonadjacent rows with incomparable traces on independent columns would give a forbidden matching, by choosing a column from each set difference. Thus the four rows form a clique. Columns 0 and 1 are nonadjacent and see complementary pairs of this clique, giving the second forbidden graph.
* If the columns form a clique, take rows for 01, 23, 02 and 13. Both complementary pairs of rows must be adjacent, since otherwise they exhibit the second forbidden graph with columns 0 through 3. Each remaining pair of rows has traces whose union contains just three columns. Adjacency of these rows would give a forbidden matching with the edge on the other two columns. The four rows consequently induce two disjoint edges.

Three columns can be shattered in this abstract graph class. Form a clique on three vertices and add eight independent vertices, one for each subset of the clique, with that subset as its neighborhood. The resulting split graph avoids two disjoint induced edges. Its only four-clique consists of the original clique and the row with full trace. Every other row misses that full-trace vertex, so no two rows see complementary pairs on the four-clique. This example concerns the two graph restrictions alone.

Four columns are attainable. Number the sixteen vertices from 0 through 15 and choose columns 14, 13, 11 and 7 in that order. The adjacency masks by row are
`[0, 49152, 41472, 63344, 35336, 52744, 43528, 65280, 32904, 54524, 41640, 61680, 35464, 52428, 43690, 32766]`.
The trace of each vertex is its own number in binary. The adjacency relation is symmetric and irreflexive, has fifty edges, and contains neither forbidden induced graph. A shattered four-set requires at least sixteen distinct traces, so the example also has the least possible number of vertices for this abstract graph class. Its Lean statement is `W390FourSharp.sharp`.

The independent verifier enumerates all 1,024 labeled five-column graphs. For each of the 1,022 mixed graphs it checks both possibilities for the edge between the two required singleton rows. For each constant graph it checks all 64 edge assignments on the four required pair rows. It tests the forbidden patterns themselves in each resulting graph and checks all eight traces and the absence of both patterns in the eleven-vertex example.

`W390FiveTrace.five_columns_forbidden` states the five-column theorem in Lean. The binding of the submitted-form H2 candidate is separate. Run `node verification/check_five_columns.js` to reproduce the finite calculation.
