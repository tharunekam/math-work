# Exact fitting errors for the five-cycle over an arbitrary field

Let the vertices of the five-cycle be 0 through 4 in cyclic order. For a matrix with arbitrary diagonal, count an unordered pair as an error if either oriented matrix entry differs from the zero-one adjacency entry. For every field the minimum numbers of errors are as follows.

| Rank upper bound | 0 | 1 | 2 | 3 or more |
|---|---:|---:|---:|---:|
| Minimum erroneous pairs | 5 | 4 | 2 | 0 |

## Lower bounds

Write Z for any set of unordered pairs whose entries may be wrong. A square submatrix whose diagonal consists of prescribed ones and whose entries strictly below the diagonal are prescribed zeros has determinant one in every field. Its rows and columns may be different vertex subsets. We require every diagonal and lower-triangular position to use two distinct vertices and to avoid Z. All other matrix entries, including the original diagonal, are unrestricted.

The supplied finite certificate covers all subsets of the ten unordered pairs. For each of the 386 sets of size at most four it gives a one-by-one minor. For each of the 176 sets of size at most three it gives a two-by-two minor. For the eleven sets of size at most one and forty of the forty-five two-pair sets it gives a three-by-three minor. The five remaining two-pair sets are the rotations of the chords (0,3) and (2,4). In particular, if at most one pair is wrong, a rank-two fit is impossible.

For the last bound the graph's symmetries leave only a cycle edge and a chord to check. If the untrusted pair is (0,1), choose row order (0,2,1) and column order (4,3,2). If it is (0,2), use the same rows and columns (4,3,0). In both cases the prescribed part is upper triangular with ones on the diagonal. The finite verifier also checks every labeled pair directly.

## Equality examples

All four witnesses have integer factorizations. Mapping the entries into any field preserves every correct zero or one, and each recorded disagreement exchanges zero and one. The examples therefore work in characteristic two as well.

* At rank zero take the zero matrix.
* At rank one take the outer product of the indicator of {0,1} with itself. The pair (0,1) fits, and the other four cycle edges are the errors.
* At rank two use the rows A=(0,1,0,1,1) and B=(1,0,1,1,1). The matrix with successive rows A, B−A, A, B, B differs in precisely the two disjoint chords (0,3) and (2,4).
* At rank three use the rows U=(−1,1,0,0,1), V=(1,−1,1,0,0), W=(0,1,−1,1,0). The rows U, V, W, U+V, V+W fit every off-diagonal entry. The diagonal is (−1,−1,−1,0,0).

Run `node cycle-rigidity.mjs --check-lean` to regenerate and validate the lower-bound certificates and all four integer factorizations. The argument establishes the exact finite rigidity profile of this graph. The general Ramsey asymptotic question in Erdős 77 remains open.

## All equality cases at rank two

Rotations and reflections divide the forty-five two-pair masks into seven classes. For six representatives the table gives a unit upper-triangular minor. The remaining five labeled masks have a rank-two fit.

| Untrusted pairs | Number of labeled masks | Row order | Column order |
|---|---:|---|---|
| (0,1) and (0,2) | 10 | (0,2,1) | (4,3,2) |
| (0,1) and (0,3) | 10 | (0,2,1) | (4,3,2) |
| (0,1) and (0,4) | 5 | (2,3,4) | (1,2,3) |
| (0,1) and (2,3) | 5 | (1,4,0) | (2,3,4) |
| (0,1) and (2,4) | 5 | (2,0,1) | (3,4,2) |
| (0,2) and (0,3) | 5 | (0,2,1) | (4,3,0) |
| (0,2) and (1,3) | 5 | attainable | attainable |

After rotating the vertices, the two erroneous pairs must be (0,3) and (2,4). The triangular certificates exclude all forty other two-pair masks. The matrix in every remaining case is determined by one nonzero field element a. With c=1/a, it is

$
\begin{pmatrix}
a-1&1&0&a&1\\
1&-1&1&0&0\\
0&1&c-1&1&c\\
a&0&1&a&1\\
1&0&c&1&c
\end{pmatrix}.
$

To see why, take rows 0 and 1 and columns 4 and 2 in that order. These four positions form the identity. At rank at most two every row x therefore equals M[x,4] times row 0 plus M[x,2] times row 1. Write a=M[0,3] and c=M[2,4]. Applying the row identity at (2,3) gives ca=1. Row 3 is the sum of rows 0 and 1, so M[1,1]=−1, M[3,0]=M[0,0]+1, and M[3,3]=a. Row 4 at column 1 gives M[4,4]=M[4,2], and column 3 gives M[4,4]a=1. Both entries equal c. Row 2 at column 1 now gives M[2,2]=c−1, and column 0 gives M[0,0]=a−1. This determines every entry. Conversely every displayed matrix obeys the same row identity, has the fixed identity minor and disagrees precisely on the two marked pairs. It is automatically symmetric, even though the optimization permits nonsymmetric matrices. Over a field of q elements there are exactly 5(q−1) labeled extremizers. The finite verifier independently solves the row constraints for q=2,3,5,7,11,13.

## All equality cases at rank one

Write a nonzero rank-one matrix as u vᵀ and let T be the intersection of the supports of u and v. Both endpoints of a cycle edge fitted in both directions must lie in T. Every nonedge inside T is erroneous. If t is the size of T and e(T) is the number of induced cycle edges, the error count is at least 5+binom(t,2)−2e(T). The maxima of e(T) at t=0,1,2,3,4,5 are respectively 0,0,1,2,3,5. Equality at four errors forces T to be a cycle edge or a three-vertex path. In either case no outside vertex is adjacent to every member of T. An extra nonzero component of either factor outside T would therefore make an additional nonedge erroneous. Both supports equal T, and every induced cycle edge of T fits in both directions.

Choose one of the bipartitions of that edge or path, fixing the choice once per support. On one part u is constant with value a and on the other it is constant with value b. The corresponding entries of v are 1/b and 1/a. Conversely every such choice produces an extremizer, and the resulting matrix depends only on a/b. There are ten possible supports and therefore exactly 10(q−1) labeled rank-one extremizers over a field of q elements.

`CycleRigidity.lean` encodes the field-uniform minimum, the list of the five permissible rank-two error masks and the integer factorizations. The module also gives the rank-two one-parameter form on the representative support and its converse. The rank-one support classification is a separate algebraic argument. The script also exhausts every rank-one matrix over the fields of orders 2, 3 and 5, checking respectively 961, 29,282 and 2,439,844 matrices.

## Disjoint rows and columns

The minimum exact fitting rank is three, while the largest rank of an adjacency submatrix on disjoint row and column sets is two. The identity on rows (0,1) and columns (4,2) realizes two. Disjoint row and column sets cannot both have three vertices among the five. Adding isolated vertices preserves both conclusions, since their rows and columns vanish in every disjoint adjacency submatrix and restricting any full fit to the five-cycle preserves its lower bound.

## Exact fits and their ranks

For an exact fit the five diagonal entries are the only choices. The row equations for a null vector x are x[i−1]+d[i]x[i]+x[i+1]=0 with subscripts modulo five. The initial pair x[0],x[1] determines all coordinates. Rank three occurs precisely when every initial pair extends cyclically. Write a=d[1], b=d[2], c=d[3]. Three recurrence steps and the equations at 4 and 0 give

$$
d_0=bc-1,\qquad d_4=ab-1,\qquad abc=a+c+1.
$$

Conversely these three identities make both closing equations hold for every initial pair. Over a field of order q there are (q−1)² possibilities with a and c nonzero, each determining b. If a=0, then c=−1 and b is arbitrary. The case c=0 contributes another q. Consequently exactly q²+1 of the q⁵ diagonals have rank three.

To obtain the remaining ranks, count pairs of a diagonal and a nonzero vector in its kernel. A vector with no zero coordinate determines its diagonal. If exactly one coordinate is zero, its neighbors must be negatives of each other and the diagonal entry there is free. With two zeros they must be nonadjacent, and the other three coordinates are determined by one nonzero parameter. Consecutive zeros would propagate to all five coordinates. Thus the incidence count is (q−1)⁵+5q(q−1)³+5q²(q−1). A rank-three matrix contributes q²−1 nonzero vectors, and a rank-four matrix contributes q−1. The resulting numbers at ranks three, four and five are q²+1, q⁴ and q⁵−q⁴−q²−1.

The last expression agrees with the five-cycle instance of Roland Bacher’s Theorem 2 on invertible Schrödinger operators over finite fields. The verifier checks the cubic rank-three condition and the full distribution by Gaussian elimination for every diagonal over the fields of orders 2, 3, 4, 5, 7, 8 and 9, including three extension fields. [Bacher, Electronic Journal of Combinatorics 22(4), 2015](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v22i4p40).
