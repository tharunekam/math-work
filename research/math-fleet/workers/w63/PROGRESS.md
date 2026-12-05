# Erdős 7 · Odd distinct covering systems

The root asks whether finitely many residue classes with pairwise distinct odd moduli greater than one can cover every integer. A solution requires an explicit cover or a proof that each proposed cover misses an integer. The development target in Root.lean is the exact registered disproof and has one open goal.

## Prime fibres

Let the common period be p·s for a prime p. Fix x missed by the classes whose ideals contain s. Each of the p lifts x+j·s must be covered. If a class covers two different lifts, its ideal contains their difference d·s with 0<d<p. It contains p·s as well. Bézout gives s in the ideal, so this class also covers x, a contradiction. Thus the fibre requires p different classes, each meeting that particular fibre and each with s outside its ideal. Erdos7Support.lean states this directly for the upstream CoveringSystem structure.

The remaining obstruction is global. The required p classes can exist for a single fibre. To refute the root, one must force a fibre with fewer compatible classes, or derive an incompatible requirement across fibres. The local bound alone does not imply that.

## Verification

The dependency pins are formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Lean v4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Helper compilation and axiom reports are tracked separately from an official root checker verdict.
