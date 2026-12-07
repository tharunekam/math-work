# Unimodular adjacency minors in Paley(17)

The actual adjacent residues are 1, 2, 4, 8, 9, 13, 15, 16 modulo 17. For disjoint row and column sets, let a supporting vertex set contain their union. Among all 131,072 vertex subsets, the maximum size of a set supporting no t-by-t adjacency minor of determinant ±1 is:

| t | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|
| maximum size | 3 | 5 | 6 | 8 | 9 | 11 | 13 | 15 |

The executable checks all 136 affine permutations used for row-set orbit reduction against every adjacency entry. For each new determinant it computes the value by both fraction-free elimination and independent signed subset expansion using arbitrary-precision integers. The JSON includes the complete avoidance histograms, witnesses at the largest size, and the counts of tested representative pairs and determinants. Run `node paley_unimodular_census.js` to reproduce the JSON.

For t=8, rows 0 through 7 and columns 8,9,11,12,13,14,15,16 give determinant −1. The sole unused vertex is 10. Translation preserves Paley adjacency, so after deleting any one vertex a unimodular 8-by-8 cross-block survives. The included integral inverse can be multiplied directly. In characteristic 2 the 17 adjacency rows all lie in the span of the first eight and the ordinary adjacency rank equals eight. The finite Lean source checks the addresses, all translations, the integral inverse, and the binary row coefficient identities. At this checkpoint the JavaScript calculation has passed both exact algorithms and the Lean check remains queued.
