# Tenth-order simplex minors and genuine integral column bases

Every square minor of order ten of an oriented triangle boundary has absolute determinant at most four on any number of ground vertices. The same holds for an oriented tetrahedral boundary on at most nine vertices. Both bounds include arbitrary row and column restrictions. Vertex complements also give the transposed bounds in the dual degrees on that same ground set, up to independent signs.

This extends W01's general bound through order nine while holding the lowest face cardinalities fixed. W01's proof is at cd97f75976c0a8368f0ecf97e35b75cd25c3a37f, research/math-fleet/workers/w01/runs/20261203-9b970b7031c0-mo364725/resume-2316/signed-basis/n4-interface/NINE-ELEMENT-UNIT-BASES.md. We adopt its connected-row and final two-neighbor argument. The generator and signed integer auditor here are independent implementations for the new order.

## Finite reduction

A zero row or column forces determinant zero. Laplace expansion on a singleton invokes the order-nine result. If the bipartite incidence graph is disconnected, a nonzero determinant requires every connected block to be square. A nonunit determinant requires a block of order at least five, by W01's first four orders. One such block has magnitude at most four by the prior order-nine theorem, and two must each have exactly five rows and magnitude at most two. In all cases their product has magnitude at most four.

We can therefore assume connected square support and at least two incidences in every row and column. The selected lower row faces are connected in their Johnson graph, which joins equal-size faces differing by one exchanged vertex. Indeed each selected column connects all its selected facets there. Successively add adjacent faces, beginning with one fixed labeled face. Each added face introduces at most one new ground vertex. For triangle boundaries the lower rows are edges, so ten connected rows use at most eleven vertices. For tetrahedral boundaries we impose the actual ground limit of nine.

Take a final selected row T whose removal leaves the row graph connected, by deleting a leaf of a spanning tree. Its at least two chosen columns contain other rows A and B. These rows are distinct because two different equal-size row faces have at most one common coface. If A,B differ by two labels on each side, T is their intersection plus one label from each difference. If A,B differ by one label on each side, their intersection plus one label outside their union gives all possibilities: a row inside A∪B could give only the same coface twice. Larger differences are impossible. These exhaust the possibilities including a new ground label.

The generator canonically relabels vertices by their number of incidences and sorted pair-incidences, exhausting all permutations in each tied class. A class in which every transposition with a fixed representative preserves the family acts by full symmetric automorphisms and can be skipped. All connected levels before the last are generated, then the two-neighbor condition and viability are applied. Viability requires at least ten distinct cofaces (the unions of adjacent row pairs) and at least two available cofaces per row.

The C++ auditor considers all ten-column subsets of the available cofaces. Zero coefficients and actual alternating unit signs are reconstructed from physical bit sets. A branch is pruned when even all remaining candidates cannot raise every row to at least two selected incidences. If no selected column has degree at least three, all selected degrees on both sides are two. Each connected block is then a cycle: its determinant is a signed sum of two perfect matching products, hence 0 or ±2. Again at most two nonunit blocks fit. All remaining choices are evaluated by integer fraction-free Bareiss elimination, with divisibility checked at each operation.

## Complete reproducible receipts

Sources are order10_row_families.cjs (131ab454d07a09e53b51b50e2ef2a8c553564e79, SHA256 6c526036f68a6251048f0ead973007c9a96ec0233db1f293af3a9a5e5607b18a) and order10_audit.cpp (3a98eac1f1b67bf0b0e0d745cac207f2597a1849, SHA256 b39366a92b1f63150c1045c7fa615b2c5b2e3fc4acaf1d57f295bc1457528c94). Compile and run

    c++ -std=c++20 -O3 -pipe -Wall -Wextra -Werror order10_audit.cpp -o check
    node order10_row_families.cjs 2 11 10 > edges.txt
    ./check < edges.txt
    node order10_row_families.cjs 3 9 10 > triangles.txt
    ./check < triangles.txt

| Lower rows | Final presentations | Canonical row families | Families with only double columns available | Exact determinant histogram 0,1,2,3,4 for evaluated square selections | Larger |
|---|---:|---:|---:|---|---:|
| Edges on up to 11 vertices | 11,158 | 1,058 | 395 | 75,175; 15,061; 1,096; 150; 1 | 0 |
| Triangles on up to 9 vertices | 735,170 | 78,187 | 26,024 | 280,861; 79,044; 7,860; 1,426; 25 | 0 |

All four processes exited zero. The SHA256 of the complete generated rows is fce87b005c0864209a1052d593b6c652d4635c17b02879f6d45a26806fb5eeca (edges), respectively 8431ea553dc756a8b00a3f7168a9b7ac7f55f2f4cca2338aaaa27b50c6d97da4 (triangles). For the triangles an independent in-memory initial generation produced the same 78,187 row families and same output digest before the clean Node replay.

By W01's index-at-most-four theorem, the corresponding relative column matroid components of rank ten have integral column bases whenever the next genuine relative differential generates the integral kernel. For corank ten use actual order-ten minors of that next differential instead. The complementary-coordinate proof uses integral lattices and requires no rank assumption on other matroid components. This includes the relative triangle-boundary rank-ten test for every three-dimensional original and the tetrahedral-boundary rank-ten test for four-dimensional originals on up to ten vertices. It also includes the six-dimensional ten-point relative rank-ten test: on nine nonapex labels its five-boundary is complementary to the transpose of a tetrahedral boundary.

No full unrestricted original is asserted. The numeric assertions above concern exactly the two grades and explicitly stated grounds.