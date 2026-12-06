# Smallest vertex weight on the original 16-vertex Vega graph

Let w be any probability weighting of the original Vega graph with 16 vertices,
and let m(w) denote the least unordered edge energy of a half, where a half
assigns mass between zero and the original capacity at every vertex and has
total mass one half. All coordinates may be distinct.

| Smallest individual capacity | Upper bound on m(w) | Gap under 1/50 |
| --- | --- | --- |
| 1/19 | 57157/2885112 | 13631/72127800 |
| 12/229 | 8376925/419108472 | 131111/10477711800 |

For a floor b/D and heavy coordinate j, define c(j) to have capacity b/D
at every vertex other than j and capacity (D-15b)/D at j. They are the sixteen
vertices of the full closed floor simplex. For every weighting in this
simplex, lambda(j)=(D*w(j)-b)/(D-16b) gives a nonnegative unit-sum vector,
and summing lambda(j)*c(j) recovers w.

Each of six orderings specifies how to fill a half at every corner. Process
the vertices in the given order, taking the smaller of the capacity and the
unfilled mass. Write H(j) for this half multiplied by 2D. At a general w,
use the half obtained by blending these sixteen corner halves with the same
lambda. This always gives the correct mass and fits w. The same construction
applies after relabeling an ordering by any of the four given automorphisms.

Average the energies of the 24 feasible halves, weighting the six families
by 97,111,294,334,151,12 and weighting the four permutations equally. For
each pair of corners i,j the corresponding symmetric quadratic coefficient
is the weighted sum of H(i)^T A H(j) over the 24 policies divided by
32 D^2 times the total family weight. Thus the average energy is a convex
combination of the 136 symmetric coefficients. At least one physical half
has energy no larger than the largest coefficient in the table.

The Python replay checks that the four permutations preserve every original
edge, verifies every corner selector against its original vertex capacities,
and evaluates each mixed coefficient by direct summation over all 41
unordered edges, using both orders on each edge. Run
`python verify_coordinate_floor.py` from this directory.
