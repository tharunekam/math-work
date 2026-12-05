# Physical column bases from the rank on either side of an exact pair

Let A and D be consecutive integer matrices on finite index sets. Assume that the image of D equals the kernel of A over the integers. Assume that A is a row and column restriction of an oriented simplex boundary and D is another such restriction, up to row signs, column signs and permutations. Write C for the labeled columns of A, which are the labeled rows of D.

In every rational column-matroid component S of A write r(S) for its rank and c(S)=|S|−r(S) for its nullity. If each component has either r(S)≤10 or c(S)≤10, the integral image of A has an integral basis of actual columns. The choice of which inequality holds may vary from one component to another. The integral image need not be saturated in the target.

## Projection to a matroid component

The rational spans of the columns in distinct components form a direct sum. Therefore the vector obtained by keeping just S in any integral relation is again a relation. Conversely a relation in S extended by zero is a relation on the entire board. Put A_S=A[:,S] and D_S=D[S,:]. Exactness now gives im D_S=ker A_S integrally. In particular the rank of D_S is c(S). This observation does not assert that the individual columns of D are supported in just one component.

For r(S)≤10 the [all-ground physical basis theorem](../all-ground-order-ten/ALL-GROUND-ORDER-TEN.md) applies directly to A_S. For c(S)≤10 apply its row version to D_S and choose c(S) coordinate rows O that form an integral basis of the row lattice of D_S. Each remaining row is an integral combination of O. Thus there is an integral matrix E that reconstructs every coordinate of D_S z from its O coordinates and is the identity on O. The O rows have full rational row rank. For any integral vector f indexed by O we can clear a nonzero common denominator to find an integer d and an integral z with (D_S z)|O=d f. Row reconstruction gives D_S z=d E f. Since A_S D_S=0 and its target group is torsion-free, A_S E f=0. Exactness produces w with D_S w=E f. In particular (D_S w)|O=f.

Take any vector of coefficients representing an element of im A_S. Subtract an integral relation matching its coordinates on O. The remaining coordinates show that the actual columns on S minus O generate im A_S. There are exactly r(S) of these and the image has rational rank r(S), so they form an integral basis. This includes rank zero, nullity zero, loops and coloops. Combining these bases is valid integrally by the same rational direct-sum argument.

## Application to the registered theorem

Use the all-degree dual physical chart of MO-364725. Fix any apex of the original vertex set. In the nontrivial range m=n+p+3, the current matrix A has rows the (p+1)-subsets avoiding the apex and columns the available (p+2)-subsets of the Alexander dual. The latter are precisely the complements of absent (n+1)-sets of the original. A is integrally onto its row group. D is the physical boundary of the next available cofaces and im D=ker A by integral acyclicity of the full dual. An integral column basis of A supplies an acyclic extension of the registered input on its original vertices.

In particular, writing f for the original number of n-dimensional facets, the total nullity is
`choose(m,n+1) − f − choose(m−1,n+1) = choose(m−1,n) − f`.
Every original whose deficit from this maximal facet count is at most ten has the required extension, irrespective of n, m and its original lower skeleton. The small complementary dimensions outside the displayed chart have already been handled in the upstream reduction. The component criterion also covers arbitrarily large rank and total nullity. The sparse case with at most ten old facets off some apex follows independently by applying the same physical rank bound to the smaller prescribed-apex matrix.

The antecedent of the unrestricted original does not give the component bounds here. The order-ten determinant estimate is a native computer-assisted result. Separate candidate Lean modules `W112.IntegralRowReconstruction` and `W112.HigherRowExtension` at `ed253fdd4a44dfdc2dd3b3d66d1701cd88ea4a5a` formalize the saturation and prescription steps and the conditional registered endpoint. They do not formalize the order-ten census or the unrestricted component hypothesis.
