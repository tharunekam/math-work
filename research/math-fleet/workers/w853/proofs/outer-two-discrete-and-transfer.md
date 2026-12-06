# An exact polynomial-time distance-minor oracle and the two outer Toeplitz bands

The natural matrix is D[i,j]=|i−j| on indices 0,…,n−1. The two outermost positive distance bands have distances n−2 and n−1. Interchanging their labels strictly increases the permanent for every n≥3.

## Proof of strict increase

For n≥4 write r=n−2 and s=n−1. The upper-right update replaces A by A+E(0,r)−E(0,s)+E(1,s). The lower-left update is its transpose, and the two sets of affected entries are disjoint. It suffices to handle the upper-right update for each of two choices of A: the original D, or D after its lower-left update. Both matrices have nonnegative entries.

Let M(i,j) be the permanent of A with row i and column j deleted. For 1≤i≤s let K_i be the permanent with rows 0,i and columns r,s deleted. In the permanent's multilinear expansion, the only pair of updated entries in distinct rows and columns is (0,r),(1,s), and it has coefficient +1. The change therefore equals M(0,r)−M(0,s)+M(1,s)+K_1.

Expand the difference of the first two minors along their differing columns. The other columns are exactly 0,…,r−1. At every residual row i from 1 through r, A[i,s]−A[i,r]=1, and at row s it equals −1. These entries are unaffected by an earlier lower-left update. Consequently M(0,r)−M(0,s)=Σ_{i=1}^r K_i−K_s.

Put L=per A[remove rows 1,s and columns r,s]. Expanding M(1,s) down column r and taking its row s term gives M(1,s)≥A[s,r]L=L. The difference K_s−L compares row 1 with row 0 of the same otherwise unchanged submatrix on columns 0,…,r−1. At column 0 this difference is +1. At every other such column it is −1. The lower-left update touches neither row. Nonnegativity gives K_s≤L+X, where X is the permanent on rows 2,…,r and columns 1,…,r−1. Expanding K_1 at row s and using column zero gives K_1≥A[s,0]X≥X. Here A[s,0] is either s or r.

Combining these inequalities bounds the increase below by Σ_{i=1}^r K_i. In particular K_1>0, since the bijection i↦i−2 on rows 2,…,s uses strictly positive entries, including after the possible lower-left update. The lower-left step is the transpose of just such an upper-right step and is therefore strictly increasing as well. For n=3 the original and interchanged permanents are respectively 4 and 8. These conclusions cover every dimension supporting the transposition. They do not compare arbitrary reorderings in the full OEIS conjecture.

## Exact transfer for arbitrary square minors

Delete any equal-size sets of rows and columns and scan the n index positions from left to right. Associate to every eventual matched edge i→j a choice of one of the |i−j| intervening unit gaps. Such marked perfect matchings count the required permanent, since diagonal edges have no mark choice. An earlier row waiting for a later column is an upper pending endpoint; an earlier column waiting for a later row is a lower pending endpoint. For a boundary state retain the respective totals u,l and unmarked counts i,j. The remaining u−i and l−j pending endpoints have already received their unique marks.

At the next position, a present row may open a new unmarked upper endpoint or close one of the l−j old marked lower endpoints. A present column independently opens an unmarked lower endpoint or closes one of the u−i old marked upper endpoints. Only old endpoints may be closed; hence the diagonal is never used. Missing rows and columns take no action. A closure has as many choices as there are eligible labelled endpoints. These are exchangeable for all future decisions after retaining the totals.

Just before crossing a gap, represent each fixed-(u,l) block by P(X,Y)=Σ b_{i,j}X^iY^j. On the gap, an arbitrary subset of the unmarked endpoints may receive its sole mark. This sends P(X,Y) to P(1+X,1+Y). Pascal addition evaluates the two univariate shifts separately with exact nonnegative integers. Start and finish in the all-zero boundary state. Pending endpoints that outnumber all remaining eligible opposite endpoints may be discarded. This sweep accounts once for each matching and each choice of all its unit-gap marks.

At a fixed stage u−l is fixed by the difference between the numbers of seen rows and seen columns. There are O(n) choices of u. Each block has O(n²) coefficients and a Pascal shift takes O(n³) additions. Thus a minor requires O(n⁵) integer arithmetic operations and O(n³) integer storage. The coefficients have O(n log(n+2)) bits since each partial history is describable using O(n) endpoint, partner, and gap indices. This is polynomial in the ordinary bit model as well.

For the six corner modifications, expand over every nonempty set of changed entries in distinct rows and columns. Its signed weight is the product of the corresponding ±1 changes times the deleted natural minor. For n≥4 the two triangular three-cell corner sets each have five rook placements including the empty one; together they give 24 nonempty placements and ten distinct minor classes under simultaneous reversal and transpose. This expansion gives a separate implementation of the exact values in the theorem.
