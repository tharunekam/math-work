# A strict finite separation: direction-constant versus direction-affine primitives

This is a new finite research witness for the remaining W163 universal-feasibility question. It refutes the tempting stronger conjecture that direction-constant primitives suffice for every internally compatible line sign. It does not refute direction-affine universal feasibility and does not solve the Ramsey endpoint.

In F2^5 use integer bit-vector labels
A = {0,2,6,9,14,23,26,28,29,31}.
Let the only positive graph edges be the three pairs among {14,26,29}. Every graph triangle sum depends only on its unordered line of three nonzero differences; an exhaustive exact check of all 120 triangles establishes this. There are 105 distinct lines: 100 occur once and five occur four times; the translation relation rank is 10. Thus these triangle signs are compatible, since any graph triangle sum has zero tetrahedron sum.

The graph has a direction-affine realization with zero constants and only these nonzero linear masks:
- direction 7, mask 16;
- direction 19, mask 4;
- direction 20, mask 20.
The value on x,x+u is parity(mask_u & x). Each mask annihilates its own direction, and the 45 edges match exactly. Therefore it is not a counterexample to affine feasibility.

On the other hand consider the simple cycle
0,2,9,14,6,26,29,31,23,28,0.
Its directions, in order, are 2,11,7,8,28,7,2,8,11,28; each occurs twice. Exactly one of its graph edges, 26--29, is positive. If the triangle signs had a direction-constant primitive h(x+y), subtract it from the graph. The resulting graph has all triangle sums zero on A, hence is a vertex cut (anchor at 0), so its sum on every cycle is zero. The putative direction-constant primitive also sums to zero on this cycle because each direction occurs twice. Contradiction.

Equivalently the eight fan triangle equations at 0 have seven zero RHS and one RHS equal to one; summing them cancels all the direction terms. DirectionConstantGap.lean formalizes the eight-equation contradiction for an arbitrary h, and checks the line consistency and affine extension on the finite witness without native_decide. Its hosted pinned check must succeed before treating the Lean declarations as verified.

The dual-rank audit with augmented start key replaced by 1 (constant-direction model) found 58 strict gaps across the same 912 structured sets: 24 random, 11 unions of flats, 23 quadratic graphs. The present example has 45 edges, 15 constant-direction dependencies, 11 of those in the cycle space, and translation rank 10, giving gap 1. The direction-affine dependency dimension is 0 on this example; thus the direction-affine graph can freely realize every edge assignment on it. Deleting any one of its ten vertices destroys the constant-direction gap. These are reproducible finite checks, not asymptotic claims.

Next use the difference between the constant and affine dual constraints to focus on sets with actual affine dependencies. The fiber-descent theorem permits restricting to trivial translation stabilizer. The exact target remains to prove or refute that every D intersect cycle-space vector lies in the span of equal-line triangle differences, and to turn a genuine nonuniform gain into unbounded log(N)/k² if possible.
