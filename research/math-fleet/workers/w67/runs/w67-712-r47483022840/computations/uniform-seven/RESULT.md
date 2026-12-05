# Seven equally weighted colours

Among all tetrahedron-free templates on seven equally weighted colours, the exact maximum ordered-triple density is **186/343**. A balanced cyclic blow-up with colour-class sizes 3, 2, 2 attains it. This is a denominator-seven slice of the weighted problem.

Write E for the number of accepted triples of distinct colours. Write A for the number of ordered pairs i → j with repeated colour i accepted in (i,i,j). A monochromatic triple would span a tetrahedron, and the two directions of one pair cannot both occur. The numerator for the seven uniform weights is 6E + 3A. In a cyclic three-part construction the numerator is 6abc + 3(a²b + b²c + c²a), which equals 186 at (3,2,2).

Any contender for this value has A + 2E ≥ 62 and A ≤ 21, hence E ≥ 21. Some ordinary six-vertex deletion contains at least ceil(4E/7) ≥ 12 triples. The first program enumerates all forty isomorphism classes of such six-vertex ordinary parents and all legal ways to attach the seventh vertex. It works in colexicographic triple order, with the largest element outermost. The resulting seven-colour cases have the following counts.

| E | Labelled ordinary families | Isomorphism classes | Maximum A |
|---|---:|---:|---:|
| 21 | 4,380,425 | 1,016 | 17 |
| 22 | 285,600 | 86 | 17 |
| 23 | 3,570 | 4 | 16 |

For each ordinary family, the out-neighbours of vertex i must be an independent set in its ordinary link. This and exclusion of opposite arcs are sufficient. Any potential tetrahedron with one repeated colour would use two out-neighbours and their ordinary link edge. Two doubled colours need opposite arcs. Quadruples of four distinct colours were already excluded. A quadruple with a triple or quadruple repetition contains a monochromatic triple. The first program chooses independent outgoing sets by vertex and obtains every one of the 1,106 optima. The second program starts with the unlabelled graph link at a fixed apex and independently counts all ordinary families by size. It verifies disjointness and multiplicity of the supplied ordinary orbits by explicit relabelling, then separately computes the maximum clique on the 42 possible directions. Both searches return 62 for max(A + 2E).

To reproduce from the repository directory:

```sh
c++ -std=c++20 -O3 uniform7.cpp -o uniform7
./uniform7 > result.json
c++ -std=c++20 -O3 verify.cpp -o verify
./verify < rows.tsv
```

The row fields are the colex ordinary mask, the number of ordinary edges, and the exact maximum number of arcs. Both recorded receipts use GCC 14.2.0. The independent verifier reads the plain numeric rows without a header.
