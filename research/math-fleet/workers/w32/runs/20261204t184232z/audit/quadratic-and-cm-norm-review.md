# Quadratic and CM norm research review

Recorded: 2026-12-04T21:42:18Z
Status: ordinary proofs reviewed by root and the indicated collaborating agents; no new Lean claim.

## Quadratic disk note

The primary Blomer–Granville Theorems 2, 5 and 6 were inspected directly. The principal form has a=u=1 in Theorem 2. In the middle range the fixed L=3 theorem applies to beta=0 with its auxiliary exponent bound; in the small range the explicit class-number estimates put kappa below 1/4. The elementary exponent calculations preserve a positive margin. The fixed-discriminant Bernays constant uses the genus factor and the lattice covolume.

The half-disk realization was checked independently: the rows ceil(k/2) and -floor(k/2) have opposite signs for k>=2, real rounding costs at most 1/2, and the exact common error radius is sqrt(1+s^2)/2. Rows 0,+1,-1 contribute at most 12R+3 possible norms. B=-A gives exact equality of cardinalities and disjointness with no trimming. The moving-discriminant calculation explicitly dominates the row loss and treats the bounded-row regime separately.

This proof applies to the specified maximal-order half-disk family. It is not a lower bound for arbitrary disjoint planar sets.

## CM algebra note

Root directly checked the Shimura class sequence, bounded allocation criterion, Hilbert-90 proof of the strongly ambiguous kernel, and the quotient's field-norm interpretation. The primary references confirm the narrow norm index, ambiguous class formulas and Hasse unit index. Their cancellation gives genus index 2^max(t-1,0), without treating the full class number as a density divisor.

The deterministic saturation proof is a finite group argument: disjoint groups of split primes supply full residue intervals for chosen generators of the image of T. It handles all allowed positive-unit cosets simultaneously. The norm-two example in Q(sqrt(-23)) verifies the need for this integral condition.

No equidistribution, leading norm-element constant, or growing-field error bound follows merely from these group identities. Those analytic steps remain a separate active task.
