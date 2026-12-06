# No uniform translation class of four-label sets in the (3,2,2) cap

Conditional strengthening of BALANCED-FIBERS.md at ac1cf3e555e54283a92bc34f95f20df2b0c85eaa. In the residual regular ternary translation model with an order-three linear symmetry of Jordan type (3,2,2), the nine four-label cell sets cannot all be translates of one fixed four-set in H. This does not exclude a cap with heterogeneous shapes or the unrestricted MO 460505 statement.

## Exact symmetry reduction

Use the coordinates and action from BALANCED-FIBERS.md, with a=(1,0,0) in H. Every invertible linear map A of H fixing a has block form A=[1 ell; 0 M] relative to H=F3*a + F3². The linear map of V given by

    (h,j,v,t) -> (A h,j+ell(v),M v,t)

commutes with N=g-I: both compositions with N take (h,j,v,t) to (A(j,v),t,0,0). Thus it preserves the orbit-label geometry and sends the fixed quadrangle Q to A Q. Normalizing j back to zero after the map changes each orbit label by a translation depending only on v, not on the original h-label. Hence the uniform translation-class property is invariant. Enumerating the 432 invertible A fixing a (their first column is a; choose the other two columns and test full rank) partitions all 234 quadrangles into three orbits of sizes 72,54,108. In ternary encoding 9*h1+3*h2+h3 the representatives are (1,3,9,13), (1,3,10,12), (1,3,10,14).

## Exact offset test, no degree restriction

Suppose C_v=C+f(v) for one of the locally admissible translation classes C of four-sets. For a cell-line direction d define

    G_d = {s in H : (s+C+C+C) intersect {0,-a+(0,d),-a-(0,d)} is empty}.

The cross-line condition is precisely sum_(v in L) f(v) in G_d for each of the twelve affine lines L of direction d. The arbitrary offsets f(v) are not assumed quadratic or to have any regularity. Adding an affine-linear H-valued function to f changes none of the line sums: over F3 each affine line contains three points whose sum is zero. This permits normalization f(0,0)=f(0,1)=f(1,0)=0.

Write R_i for row sums and C_i for column sums (here C_i denotes a sum, not a cell set). Row sums must lie in G_(0,1), column sums in G_(1,0), and their totals must coincide. Every normalized matrix with these given row and column sums has the form

    [ 0      0       R0                 ]
    [ 0      x       R1-x               ]
    [ C0     C1-x    R2-C0-C1+x         ]

for one x in H, by solving the row and column equations. Conversely this matrix satisfies all of them by equality of totals. Enumerate the possible diagonal main-line sum D in G_(1,1). Its value is R2-C0-C1-x, so D determines x uniquely. Check the three diagonals j=i+b and the three diagonals j=b-i against their respective allowed sets. This exhausts every offset assignment up to the justified affine normalization.

## Exact result

| Q orbit size | Local four-set classes | Classes with nonempty G_d in every direction | Offset checks after main diagonal constraint | Survivors |
|---:|---:|---:|---:|---:|
|72|35|30|9,565,959|0|
|54|12|8|3,188,650|0|
|108|16|14|6,377,296|0|

The 19,131,905 tests on representatives are exhaustive and contain no cutoff. The first Python enumeration solved x from D, while the independent JavaScript verifier instead iterates every x and checks its main diagonal first, then directly sums all six diagonal lines. Both enumerate the quadrangle orbits separately and recover identical counts. The two Python runs together completed all three rows; an initial combined invocation timed out after the first two rows, and the final row was executed separately to completion without changing the domain. No conclusion is based on the timed-out portion.

The independently executed JS source verify-uniform-shape.mjs is published at 9983de72a532d9e9b3087325063d9d38a53577f8, Git blob 56c94ca437ca47251c4be4336390833c628a9c2d, and was read back exactly. Run node verify-uniform-shape.mjs. It is self-contained. Its optional earlier quadratic-only check also has zero survivors, but the arbitrary-offset proof subsumes that relaxation.

Thus at least two distinct translation classes must occur among the nine cell sets. This leaves the heterogeneous-shape cases open; a cap itself would still need a host partition and all original geometry axioms. No Lean-kernel result, unrestricted root proof, upstream submission, merge, or change of a reserved construction interval is claimed.
