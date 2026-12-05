# Acyclic joins of three explicit prime-torsion complexes

Let T3 and T5 be the left and right factors in `PROOF.md`. Let T43 be the downward closure of the following 56 tetrahedra, again in zero-based lexicographic order on four-element subsets of nine vertices.

```text
0,56,91,111,46,15,3,2,58,21,71,101,40,12,10,64,97,115,48,88,34,14,67,99,39,83,108,44,16,68,24,73,102,117,49,20,70,100,116,123,125,55,28,76,104,41,84,31,78,35,80,106,119,124,54,90
```

**Theorem.** Form any finite, nonempty join of disjoint copies of these three complexes, allowing arbitrary repetition. The join is integral-acyclic exactly when at least two of the three factor types occur. In every integral-acyclic case it admits an acyclic extension on the same vertices, in the same dimension, with the full codimension-one skeleton.

T43 has face numbers (9,36,84,56). Integer Smith reduction gives augmented boundary ranks 1,8,28,56, with precisely one nonunit Smith factor of 43 in its top boundary. Thus T3, T5 and T43 have sole reduced integral homology groups in dimension two, cyclic of the indicated prime orders. Distinct factors already have integral-acyclic join by the tensor and Tor terms of the join Künneth formula. Joining a nonempty integral-acyclic complex with further nonempty complexes preserves integral acyclicity. If only a single prime p occurs, each factor has nonzero reduced homology over the field of order p, so the join has nonzero reduced mod-p homology by field Künneth. Integral acyclicity would imply mod-p acyclicity by universal coefficients.

## Stability of completion under arbitrary joins

Let a finite complex K have a same-vertex integral-acyclic completion Z of dimension d≥1 with the full (d−1)-skeleton. For any finite, nonempty complex W of dimension e≥0 on disjoint vertices, K*W has such a completion of dimension d+e+1, even if W has nonzero reduced homology. Choose any apex x in Z. The boundaries of the d-facets of Z are a basis of the integral (d−1)-cycle lattice of the full (d−1)-skeleton, by acyclicity and the vanishing of chains in degree d+1. Restriction to d-element ridges avoiding x is an integral chart, whose unit vectors are the corresponding apex boundaries (also for d=1 using augmented cycles). The resulting square matrix U has determinant ±1.

For each (e+1)-element facet w of W, take all join chart rows r∪w with r one of these d-element chart ridges. On all product facet columns z∪w′, these rows give U up to row and column signs when w=w′, and zero when w≠w′. Deleting a W-vertex from such a product has the wrong bidegree to contribute. Thus the selected square minor on the top faces of Z*W is a direct sum of copies of U up to signs, with determinant ±1. Complete with the remaining apex columns and include the full lower skeleton. Every face of Z*W below the new top dimension is automatically included, even for nonpure W. This proves the asserted closure and applies inductively to any number of factors. In particular it suffices to decide the three pairwise joins in the theorem.

## Direct integral certificates for the three pairs

| Factors | Apex in left-right labels 0–17 | Unit minor size | Final independent integer elimination |
|---|---:|---:|---|
| T3*T5 | 9 | 1,225 | Physical sparse elimination followed by a 3-square determinant. Independent exact matched-block verification gave determinant +1 on the entire labeled submatrix. |
| T43*T3 | 0 | 1,960 | 1,830 unit column removals and 118 unit row pivots, then exact 12-square determinant of absolute value one. |
| T43*T5 | 7 | 1,960 | 1,849 unit column removals and 91 unit row pivots, then exact 20-square determinant of absolute value one. |

For the first pair, `physical-rows.json` lists every selected unsigned physical ridge mask. The independent checker reconstructed all incidence signs from the vertex sets and found 2,803 nonzeros. After matching the rows to the columns it identified 1,117 one-square diagonal blocks and one 108-square block. Fraction-free elimination gave determinant −1 on the large block. Combined with the singleton factors and ordering signs, the full determinant is +1.

For the second and third pairs, `three-prime-family.js` contains fixed exact ridge-selection recipes and reconstructs every physical row. It projects away from the indicated vertex in T43, removes the old apex columns, then uses actual degree-two ridge rows as a forest in each product of signed adjacency components. For T43*T3 the twelve product components are refined by splitting one vertex. Thirteen exceptional physical rows complete the resulting forest. For T43*T5 the twenty-eight product components remain intact, with twenty-eight exceptional physical rows. The choices were discovered by exact small minors and rational-basis search, respectively. Verifying them uses only exact finite arithmetic: the script builds each full physical signed boundary, performs elementary unit eliminations, and checks every Bareiss division in the final square block. The full unit minor gives a basis of the top cycle lattice after adjoining the complement of its chart rows as apex simplices, proving each pair's completion. The output of the program and all row sets can be reproduced as follows.

```sh
node three-prime-family.js
node three-prime-family.js --rows-3
node three-prime-family.js --rows-5
```

Code revision `22ca60d9389b933cd43d2b9aeabf7efaeaf895f9`. These finite integral certificates and the stability lemma settle joins of the three specified triangulations in unbounded dimension. The general root remains open.
