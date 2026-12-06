# Exact conference order and the rational two-square obstruction

The original Ramsey conference calculation says that an actual diagonal k-avoider at N=4B+1, B=R(k−2,k)>0, has all centered row sums zero and every same-color edge lies in B−1 triangles. The new RamseyConferenceBorder.lean constructs an explicit integral square matrix on Option V by adjoining one all-ones border to the zero-diagonal signed adjacency table. On the finite graph, its Gram matrix is N times the identity. The native proof of this new adapter is pending.

Brouwer and Haemers, *Spectra of Graphs*, Theorem 9.4.2, give the classical arithmetic implication. The order of a symmetric conference matrix is 4B+2, and N=4B+1 must be a sum of two integral squares. For example, if R(3,5)≤14 then a diagonal 5-avoider on 57 vertices would have B=14 by the order inequality, but 57=3·19 is not a sum of two squares. This would yield R(5,5)≤57 via this method; stronger estimates for R(5,5) are already known. Similarly 2361=3·787 fails the sum-of-squares test. Each numerical application also requires its appropriate sharp off-diagonal input.

An external Lean formalization by Wang and collaborators implements the two reusable rational matrix steps, matCongrOneOfFourDiv and oplusLeftCancel, in CombinatorialDesign/MatrixCongruence.lean. The underlying equation and Witt cancellation are described in their ITP 2026 formalization of the Bruck–Ryser–Chowla theorem. The immutable external source is commit 2f5c3f801e575a535881e8533750779c7074295f, Lean 4.27.0 with Mathlib a3a10db0e9d66acbebf76c5e6a135066525ac900. Integration on Lean 4.33.1 and the rational-to-integral sum-of-two-squares step remain pending. The present certificate adds no external axiom. The board parent still has one open convergence goal.

References

- https://link.springer.com/article/10.1007/s10623-021-00858-8
- https://drops.dagstuhl.de/storage/00lipics/lipics-vol382-itp2026/html/LIPIcs.ITP.2026.19/LIPIcs.ITP.2026.19.html
- https://github.com/ericwang2004/combinatorial-designs-formalization/blob/2f5c3f801e575a535881e8533750779c7074295f/CombinatorialDesign/MatrixCongruence.lean
