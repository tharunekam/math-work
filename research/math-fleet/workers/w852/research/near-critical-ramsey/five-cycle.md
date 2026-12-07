# Exact fitting errors for the five-cycle over an arbitrary field

Let the vertices of the five-cycle be 0 through 4 in cyclic order. For a matrix with arbitrary diagonal, count an unordered pair as an error if either oriented matrix entry differs from the zero-one adjacency entry. For every field the minimum numbers of errors are as follows.

| Rank upper bound | 0 | 1 | 2 | 3 or more |
|---|---:|---:|---:|---:|
| Minimum erroneous pairs | 5 | 4 | 2 | 0 |

## Lower bounds

Write Z for any set of unordered pairs whose entries may be wrong. A square submatrix whose diagonal consists of prescribed ones and whose entries strictly below the diagonal are prescribed zeros has determinant one in every field. Its rows and columns may be different vertex subsets. We require every diagonal and lower-triangular position to use two distinct vertices and to avoid Z. All other matrix entries, including the original diagonal, are unrestricted.

The supplied finite certificate covers all subsets of the ten unordered pairs. For each of the 386 sets of size at most four it gives a one-by-one minor. For each of the 176 sets of size at most three it gives a two-by-two minor. For the eleven sets of size at most one it gives a three-by-three minor. In particular, if at most one pair is wrong, a rank-two fit is impossible.

For the last bound the graph's symmetries leave only a cycle edge and a chord to check. If the untrusted pair is (0,1), choose row order (0,2,1) and column order (4,3,2). If it is (0,2), use the same rows and columns (4,3,0). In both cases the prescribed part is upper triangular with ones on the diagonal. The finite verifier also checks every labeled pair directly.

## Equality examples

All four witnesses have integer factorizations. Mapping the entries into any field preserves every correct zero or one, and each recorded disagreement exchanges zero and one. The examples therefore work in characteristic two as well.

* At rank zero take the zero matrix.
* At rank one take the outer product of the indicator of {0,1} with itself. The pair (0,1) fits, and the other four cycle edges are the errors.
* At rank two use the rows A=(0,1,0,1,1) and B=(1,0,1,1,1). The matrix with successive rows A, B−A, A, B, B differs in precisely the two disjoint chords (0,3) and (2,4).
* At rank three use the rows U=(−1,1,0,0,1), V=(1,−1,1,0,0), W=(0,1,−1,1,0). The rows U, V, W, U+V, V+W fit every off-diagonal entry. The diagonal is (−1,−1,−1,0,0).

Run `node cycle-rigidity.mjs` to regenerate and validate the lower-bound certificates and all four integer factorizations. The argument establishes the exact finite rigidity profile of this graph. The general Ramsey asymptotic question in Erdős 77 remains open.
