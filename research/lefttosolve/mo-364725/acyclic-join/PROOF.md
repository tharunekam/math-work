# An integral-acyclic join outside the sparse parity criteria

Take disjoint left and right sets of nine vertices, labeled 0 through 8 in each factor. In each, tetrahedra are numbered from zero in the lexicographic ordering of four-element subsets. Use the downward closures of the following two lists.

```text
L = 9,63,96,114,47,87,33,10,64,97,115,48,88,34,20,70,100,116,123,125,55,28,76,104,41,84,31,78,29,77,105,42,85,32,79
R = 3,58,92,37,12,5,60,94,39,14,7,61,22,71,26,10,64,25,74,29,16,66,96,112,47,18,68,98,114,49,30,75,101,40,81
```

Shift the right vertex labels up by 9 and take the simplicial join X. It is a pure seven-complex on 18 vertices with 1,225 forced facets. There are 4,305 seven-element ridges in X. These concrete factors are the odd-primary seeds of the independent three-dimensional searches on this branch.

## Integral homology and failure of the sparse criterion

| Factor | Counts in dimensions 0,1,2,3 | Augmented boundary ranks | Nonunit Smith factors |
|---|---|---|---|
| L | 9,36,63,35 | 1,8,28,35 | one 3 in the top boundary |
| R | 9,33,60,35 | 1,8,25,35 | one 5 in the top boundary |

The ranks give no free reduced homology and the Smith factors give reduced homology only in degree two, respectively cyclic of orders three and five. In the augmented simplicial join chain complex, the tensor and Tor terms in the integral Künneth formula all vanish. Thus X is an actual integral-acyclic input.

The full seven-ridge set has size 31,824, of which 27,519 are missing from X. The lattice of projected candidate boundaries on the missing ridge coordinates has rank 18,223, since the full cycle lattice has rank 19,448 and its projection kernel consists of the 1,225 independent old boundaries. Among 43,758 possible eight-vertex top simplices, all 42,533 outside X have at least three missing ridges. The mod-2 rank supplied by columns having at most two missing ridges is therefore zero. For each candidate apex v, split off all unused ridges avoiding v. The remaining required rank ranges from 840 to 2,100 depending on v, and the surviving sparse rank is still zero. This rules out a spanning sparse-column certificate after every such apex split, including every subset of its eligible unused ridges. Indeed, X is pure, its unused ridges are exactly its missing ones, and the columns surviving a smaller split continue to have either zero or at least three missing entries. Each smaller split also leaves at least as much required rank.

## A physical unit minor and an explicit integral completion

Fix apex 9 and project the full six-cycle lattice to the 19,448 coordinates of seven-element sets avoiding 9. The columns corresponding to the 630 old facets that contain the apex have individual unit pivots. Among the remaining 595 old facet columns there are two Cartesian products of signed ridge-adjacency graphs. On the left, all 35 tetrahedra form a single consistently orientable component on the two-entry ridge rows. On the right, removing the 18 tetrahedra containing the apex, together with their own pivot rows, gives components of sizes 7 and 10. After harmless sign choices, their Cartesian graph rows are differences of adjacent facet generators.

Separate vertex (6,0) of the first product as a singleton; the indices refer to the list ordering in the code after removal of the right apex simplices. The three resulting parts have sizes 1,244,350. A forest with one spanning tree per part supplies 592 actual chart rows. The three further physical ridge masks 40069, 39109 and 25739, in coordinate order singleton, remainder of the first product, second product, have signed incidence sums within the three parts
```text
1  2   0
1  1   1
0  1  -2
```
whose determinant is 1. Forest differences identify the generators within each part without torsion. Reinstating the 630 apex pivots gives a physical unit minor of order 1,225. Coning every complementary chart row to 9 therefore extends the old facets by 18,223 top simplices. Adjoin the complete six-skeleton. These top boundaries give an integral basis of the full six-cycle lattice, which proves the resulting complex is acyclic and has exact dimension seven.

The Cartesian-graph technique builds on the W01 Moore disk product proof, `general-phase3/multiprime/product/PRODUCT-BRANCH-UNITS.md`. Here the second factor has two oriented regular sheets with signed singular row types (2,1) and (1,−2), so one singleton suffices for the integral cancellation. In general a first-factor branch of sum p and a split singleton of incidence 1 can change a signed two-sheet determinant D by p times the other-sheet entry of an independently chosen second-factor row. This explains the particular cancellation of 5 and 2·3 above.

The full list of physical rows is in `physical-rows.json`. A separate evaluation in `full-unit.js` constructs the physical signed 1,225-square boundary submatrix directly from the two seed lists and the selected rows. It used 1,117 single-column unit eliminations and 105 row unit pivots before checking the final matrix
```text
-2  1   0
-1  1  -1
-1  0   2
```
has absolute determinant one. No floating-point approximation or randomized test enters this verification. The selected row masks use bit i for vertex i from 0 to 17.

```sh
node verify-factors-and-sparse.js
node full-unit.js
node full-unit.js --rows
```

This example is completely decided by finite integral certificates. It is outside the verified sparse sufficient condition and inside the original conclusion. The unrestricted root remains open.
