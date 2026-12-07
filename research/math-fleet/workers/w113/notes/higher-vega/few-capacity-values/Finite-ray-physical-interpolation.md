# Finite-ray sparse-half interpolation with signed quadratic certificates

On any finite list of coordinate sites and any finite list of graph edges, take an arbitrary finite list of capacity rays. For each ray and each member of a nonempty finite portfolio, give a physical doubled half. Its entries are between zero and twice the corresponding capacities and its total equals the original mass. Give the members positive weights. Neither the portfolio size nor the number of rays is bounded.

For rays i and j let M(i,j) be the portfolio-weighted sum of 4 S(i) S(j) minus 25 times the symmetric edge pairing of the two selected half vectors. Here S is the original total mass. At arbitrary nonnegative ray coefficients a, if the full quadratic form aᵀMa is nonnegative, at least one actual portfolio member gives a feasible interpolated half with unordered energy at most S²/50. For a capacity-one graph the bound is 1/50. No division or normalization of the portfolio weights enters the formal argument.

The new kernel theorem `W113.FiniteCapacityInterpolation.finite_ray_sparse_half` proves the full finite-dimensional statement, including physical box bounds, mass equality, the bilinear identity and selection of an actual rule. Its immediate entrywise certificate `form_nonneg` accepts nonnegative mixed controls in any dimension. The second theorem `W113.SquareCapacityCertificate.square_certificate_sparse_half` accepts matrices built as sums of entrywise nonnegative matrices and nonnegative multiples of outer products of signed vectors. This permits negative mixed controls. Its algebraic identity for an outer product is b times the square of the linear form in the ray weights.

The third theorem, `W113.SchurCapacityCertificate.rounded_schur_sparse_half`, covers the rounded signed elimination used by the physical price checker. A positive pivot d, a vector b below the true cross row, and a tail matrix T are accepted when λTᵢⱼ + bᵢbⱼ ≤ dMᵢⱼ on the remaining rays and λ ≥ 0. Completing the square gives a nonnegative tail throughout the cone. A nonnegative pivot row may be dropped directly. The proof also tracks arbitrary nonnegative diagonal changes of ray scale and any positive global rescaling. Consequently one can floor the normalized matrix entries and verify the integer inequalities at each successive pivot. When the checker uses λ=d and bᵢ=min(0,Mₖᵢ), its downward-rounded Schur update satisfies the stated bound entry by entry.

The proofs hold over any linearly ordered commutative ring with the stated Lean order structures. Specializing to the reals and taking one arbitrary vector of nonnegative coefficients supplies the result throughout the cone. The finite graph conclusion from a real half also uses the separate vertex rounding argument. The matrix theorem is conditional on the explicit certificate supplied for a particular cone.

All three source files compiled under Lean 4.33.1. Their printed axiom dependencies are propext, Classical.choice and Quot.sound. The source digests, native object digests and log digests are in [finite-interpolation-native.json](finite-interpolation-native.json).

```sh
LEAN_PATH=. lean -o CapacityQuadratics.olean CapacityQuadratics.lean
LEAN_PATH=. lean -o CapacityInterpolation.olean CapacityInterpolation.lean
LEAN_PATH=. lean -o FiniteCapacityInterpolation.olean FiniteCapacityInterpolation.lean
LEAN_PATH=. lean -o SquareCapacityCertificate.olean SquareCapacityCertificate.lean
LEAN_PATH=. lean -o SchurCapacityCertificate.olean SchurCapacityCertificate.lean
```
