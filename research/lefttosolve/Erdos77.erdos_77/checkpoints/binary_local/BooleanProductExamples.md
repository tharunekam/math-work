# Finite checks of the sixteen projected-pair Boolean rules

The two factors in each example are both the Paley graph on the indicated prime order, with red adjacency defined by a nonzero quadratic residue modulo that prime. The script enumerates all monochromatic seed cliques of the target size before constructing each product.

- On the 17 by 17 grid, all sixteen rules admit an explicit monochromatic 9-clique. Each color in the Paley(17) seed contains three vertex-disjoint triangles. The script checks the 36 unordered pairs in each of the sixteen witnesses and records all vertex coordinates as indices \(17i+j\). This excludes these exact products from \((8,8)\)-avoidance, sharpening the uniform critical-graph conclusion at \(k=4\) for this particular graph.
- On the 5 by 5 grid, the two factors are both the 5-cycle. An exhaustive clique search returns the actual maximum size in each color for every truth table. With table bits indexed by \(2a+b\), masks 3, 5, 10 and 12 give maximum clique size 4 in both colors. Masks 6 and 9 give maximum size 5 in both. Exactly ten of the sixteen rules avoid a monochromatic 6-clique. This records genuine small exceptions to the large-index obstruction.

The exact enumerator tests all unchecked alternatives remaining after its cardinality bound. All returned maximum-clique witnesses are listed in the JSON. These are finite computations and the general structural bounds in the new Lean family have a separate checker.
