# Scalar convex order and the one-exceptional polynomial face

Let `n=m+1 ≥ 4` and `r=2m`. Lean proves convex order for
`X=n Bin(r,1/n)` and `Y=2 Bin(m,1/2)+r Ber(1/2)`, with independent
summands in Y. The expectations are explicit finite binomial sums.

- `ScalarBase.lean`, theorem `MO121687.Scalar.scalar_convex_order`, proves
  `E φ(Y) ≤ E φ(X)` for every convex real-valued function. The companion
  `scalar_stop_loss` proves the call inequality for every real threshold.
  The proof checks the strikes `n,2n,3n` and interpolates between them.
  It also proves both normalized polynomial coefficient inequalities.
- `HomogeneousFaces.lean`, theorem `MO121687.Scalar.indexed_face_coeff_nonneg`,
  proves nonnegativity for every bivariate rational monomial of the original
  indexed sum and product when coordinate zero receives `z+u` and the other
  coordinates receive `z`, or coordinate zero receives `z` and the others
  receive `z+u`. The exponent function is arbitrary. The source proves the
  indexed expression equals the explicit one-exceptional expression and
  restores the variable `z` by homogenization.

The full multivariate conjecture with independently varying cumulative
increments remains open. No official full-root checker or submission was
attempted for these specializations.

## Standalone compiler receipts

Both commands exited zero with Lean 4.33.1, Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474` and Formal Conjectures
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

| Source | Source SHA-256 | Compiler log SHA-256 | Receipt |
| --- | --- | --- | --- |
| `ScalarBase.lean` | `ef36f839d7dd92260b4c1bfb30a3ea7c53fa18b79a19462af91e2c79be51119a` | `67dfb5cc41f758db679367c79ac710121f207a5a59f22f8d9eecd0801314c6ad` | `ScalarBase.check.json` |
| `HomogeneousFaces.lean` | `80cedc78ee1a1a97938be4487f1535ab7feced463a17231884acc496b31fc399` | `4866e6f182b9c11d953f52c1ba8981904c948a42b0fe3f206161365c7b35d86a` | `HomogeneousFaces.check.json` |

The corresponding `.log` files contain 16 and 3 axiom reports. All 19 list
exactly `propext`, `Classical.choice`, and `Quot.sound`.
`axiom-audit.json` records the declaration-level results.

To reproduce in this checkout, run from this directory, in order:

```sh
python3 check.py ScalarBase.lean
python3 check.py HomogeneousFaces.lean
python3 audit.py ScalarBase HomogeneousFaces
```
