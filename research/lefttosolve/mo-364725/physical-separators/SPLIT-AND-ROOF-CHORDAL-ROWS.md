# Integral bases for split Johnson graphs and elimination of roof neighborhoods

Let R be an independent spanning choice of lower simplex rows of a signed simplicial boundary restriction A. Projection to R preserves all integral column relations.

## Split rows in unrestricted rank

If the Johnson adjacency graph on R is a split graph (a clique C and an independent set P), there is a physical integral column basis whenever A has a physical integral-exact next boundary D. If C has a common codimension-one core, integral exactness is unnecessary.

No simplex column contains two P rows. A Johnson clique is either contained in a single (q+1)-vertex roof or consists of q-subsets sharing a (q−1)-subset. In the roof case only the roof itself can contain two C rows. Thus at most one column has more than two entries in this projection. The [exceptional-column theorem](FOUR-EXCEPTIONAL-CHAMBERS.md) gives the conclusion for the exact pair.

In the common-core case write K for the (q−1)-subset, and move any remaining row containing K into C. For p∈P to occur in a column with a C row it must omit just one vertex of K and have two labels outside K. That column is then uniquely K∪p. Each p consequently has at most one nonsingleton column. When p has a signed singleton, keep that singleton and project away p: any projected basis lifts with the singleton by adjusting its coefficient. When p has no singleton, its unique nonzero column, if it exists, is a coloop. Keep the coloop, remove that row and column, and lift a basis of the remaining submatrix; every relation has zero coefficient on the coloop. A zero row can be dropped. Repeat on P. On C each remaining column has at most two entries and the signed graph forest construction gives an actual intrinsic basis. This proves the stronger common-core assertion without D.

## Roof neighborhoods

The same elimination applies whenever the closed Johnson neighborhood of a row p lies in a common roof. Every nonsingleton column containing p and any of its neighbors is uniquely that same roof. The operations also preserve exactness at the middle group if it is available: for a singleton pivot, each reduced relation lifts with its unique pivot coefficient, and we project D by dropping that coordinate. For a coloop every relation has coefficient zero there, including every physical column of D. Removing a zero lower row changes no relations.

If the Johnson graph is chordal and each maximal clique of at least three vertices is contained in a roof, **the projected boundary matrix is totally unimodular**. Take any square submatrix on arbitrary rows and columns. The induced Johnson graph is still chordal; every clique lies in some roof (also true for singletons and pairs). A nonempty finite chordal graph has a simplicial vertex p, so its closed neighborhood lies in a roof. If a column has at most one nonzero, its determinant vanishes or reduces up to sign to a smaller minor. If all columns have at least two nonzeros, the p-row has at most one entry by uniqueness of the roof, and expansion gives the same reduction. Induction from the empty minor gives the claimed bound. This assertion uses no exactness hypothesis.

Successive roof neighborhoods may similarly be removed before invoking any other suitable basis theorem, including the [rank-fifteen exact result](EXACT-RANK-FIFTEEN.md) on the remaining blocks.
