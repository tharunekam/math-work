# Normalized-unit repair after the first actual compiler run

This attempt preserves the original source and executable guard in the parent directory. It does not claim kernel acceptance: another pinned run is required.

Observed evidence: `lean-evidence/finite-product/attempt-1/proof.log`, from the actual fourth helper run, reports errors in the unit module and a separate obsolete coefficient-lemma name in the finite-grid dependency. The latter is repaired by that module's owner, not here.

## Exact repairs

| Actual diagnostic | Repair in this attempt |
|---|---|
| The constant coefficient proof knows `e ≠ 0` but needs `0 ≠ e`. | Add `Ne.symm he` only in the nonzero branch of `oneSubPowPolynomial_coeff_zero`. |
| The normalized index-one value leaves an `if True` expression. | Use `simp [normalizedCyclotomic]` at this exact step. |
| The divisor-product proof reaches its default heartbeat limit. | Give `Finset.mul_prod_erase` its explicit divisor set and polynomial-valued function, compose the resulting equality with the cyclotomic product identity, and replace both `ring` calls by elementary `neg_mul`/`neg_sub` equalities. The runtime budget is unchanged. |
| The private product coercion statement elaborates as a product of ambient coercions and does not match `Units.ext`'s coerced unit product. | Explicitly type the entire inner product as `(PowerSeries ℤ)ˣ`, and the polynomial product as `Polynomial ℤ`, before coercing either result. |
| The ambient Möbius product and its literal guard request `HPow (PowerSeries ℤ) ℤ`. | Explicitly type each integer power as `(PowerSeries ℤ)ˣ` before its coercion to `PowerSeries ℤ`, in both the theorem and the guard. |
| The exceptional index-one coefficient proof does not reduce coefficients of `1` and `X` under the pinned simplifier set. | Include `Polynomial.coeff_one` and `Polynomial.coeff_X` explicitly. |

There are no changes to the four selected theorem names or their intended mathematical hypotheses and conclusions. The changed guard is an explicit type annotation required to express the intended unit power; it does not add a hypothesis or weaken a conclusion. It remains four standalone, root-qualified literal `example` blocks in the established order.

No `set_option`, new axiom, `sorry`, custom validator, runtime-profile change, or compiler-success assertion is introduced. The original failed artifact and its dependency axiom reports remain evidence of the failed first attempt, not acceptance of this repair.
