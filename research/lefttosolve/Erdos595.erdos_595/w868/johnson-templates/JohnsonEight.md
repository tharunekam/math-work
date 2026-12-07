# A sharp eight-point obstruction to representing prescribed triangles

For a linearly ordered set of size n, give every four-element subset one edge of an arbitrary simple graph G. Edge labels may repeat. For each increasing quintuple a,b,c,d,e, require the three edges with labels bcde, abde and abcd to form a triangle. Such an assignment into some K4-free G exists exactly when n ≤ 7. A single K3 suffices for every positive instance. The universal eight-point exclusion allows hosts of any cardinality.

This concerns the three designated deletions of a **five**-point top at positions 0, 2 and 4. If two extra ordered ground points are required at the end of every top, the corresponding threshold is ten. Fixing the trailing pair gives the upper bound, and for the lower bound each trailing pair can use its own seven-point assignment on the preceding points.

## The eight-point proof

Identify an edge with the characteristic function of its two endpoints over F₂. The three vectors around a triangle sum to zero. Suppose A, B, C and their three pairwise sums are all edge vectors. Each pair of A, B, C meets. Three such distinct edges form either a triangle or a star. In the star case, the three pairwise sums give every edge among its leaves. The four vertices then form a K4. Thus A+B+C=0 in a K4-free target. This local fact is also the triangle property of the triangular line graph.

Here four digits denote the edge vector on that quadruple. On ordered points 0 through 6 let X=0124, Y=0145 and Z=0156. The five-point conditions give X+Y=1245 and Y+Z=1456. Summing the conditions on 01234, 01235, 01245, 01345, 01356, 12345, 12356, 13456 and 23456 cancels every term except X, Z and 1256. Thus X+Z=1256, and the local fact gives X+Y+Z=0.

Use the same seven-point argument on the ordered set 0,1,2,3,4,6,7 to obtain 0124+0146+0167=0. Add those two equations and the conditions on 01456, 01467 and 14567. Every vector cancels except 4567. This forces a graph edge to have zero incidence vector, which contradicts its two distinct endpoints.

## The seven-point proof

Encode each increasing quadruple by the sum of the four powers of two at its indices. In K3 assign the edge opposite vertex 0 to masks 15, 51, 57, 60, 71, 77, 83, 89, 92, 101, 102, 106 and 113. Use the edge opposite vertex 1 for masks 27, 45, 46, 53, 54, 75, 85, 86, 99 and 120. Use the edge opposite vertex 2 for the remaining quadruples. The three designated deletions receive distinct labels on each of the 21 five-point tops. The Lean kernel checks this finite table directly. Restriction gives all smaller ground sets.

## Verification and scope

JohnsonEight.lean proves the sharp equivalence for actual triangles in an arbitrary simple graph. Its only local module dependency is JohnsonEightLocal.lean. JohnsonEight.supplemental.json contains the four axiom reports and source digests. The colour table and the nine-term Boolean cancellation both use kernel reduction.

The uniform five-point template therefore fails before it can furnish an infinite witness to Erdős 595. The theorem allows arbitrary choices of endpoints and repeated edge labels. The larger vertex-Ramsey construction and the original countable edge-colour question have different requirements.
