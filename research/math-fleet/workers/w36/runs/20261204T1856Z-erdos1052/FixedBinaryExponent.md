# Finiteness for a fixed or bounded binary exponent

## Complete result

The self-contained file `FixedBinaryExponent.lean` combines the completed bounded-product finiteness theorem with the binary divisibility budget.

For every natural a, the set of finite sets s of odd naturals satisfying

```text
(2^a + 1) · ∏ q∈s (q+1) = 2^(a+1) · ∏ q∈s q
```

is finite. The represented numbers `2^a · ∏ q∈s q` are finite in number for each fixed a and remain finite in number when a ranges over any fixed bounded interval `a ≤ A`.

Public theorem names, all in `UnitaryPerfectResearch`:

- `finite_odd_factor_solutions`
- `finite_binary_balance_numbers`
- `finite_fixed_binary_exponent` (explicit existential number-set form)
- `finite_bounded_binary_exponent` (explicit existential form with a ≤ A)

## Reasoning

Every odd q contributes a factor of 2 to q+1, while the product of the odd q is coprime to 2. The balance equation therefore implies `s.card ≤ a+1`; this is the previously checked `component_count_le_binary_budget`.

Odd natural numbers are positive. Apply `MathFleet.W36.finite_product_solutions` with cardinality bound a+1, numerator 2^a+1 and denominator 2^(a+1). Its numerator is positive for every a. Taking the image under s ↦ 2^a · ∏q then proves fixed-exponent finiteness. A finite union over a ∈ {0,…,A} proves bounded-exponent finiteness.

## Assembly and verification

The checked declaration bodies from `BoundedFactors.lean` and `BinaryBudget.lean` occur once in the new source. Their imports were merged without duplication. The file needs only installed Mathlib imports; it does not depend on unbuilt local .olean files.

`FixedBinaryExponent.receipt.json` records the exact final source hash, origin-source hashes, command, compiler and dependency pins, complete stdout/stderr and exit status. Compilation uses `lean -DwarningAsError=true` under the pinned Lean 4.33.1 environment.

All four new theorem axiom audits contain only propext, Classical.choice and Quot.sound. No sorry, admit or custom axiom occurs in the source.

## Exact scope and remaining gap

These results establish finiteness for fixed or bounded a. They do **not** prove that a is bounded across all unitary perfect numbers.

The balance predicate alone does not assert that the factors are prime powers, pairwise coprime, or maximal prime-power components of a given integer. It is a deliberately larger finite collection suitable for a later subset argument.

The theorem permits a=0. In that case the empty factor set balances and represents 1. This is harmless for the stated generic finiteness result and is **not** a claim that 1 is unitary perfect. The bridge to actual even unitary perfect numbers must establish its own representation conditions, including a>0 where appropriate.

Erdős 1052 remains open in this work until the complete representation bridge and an unconditional uniform bound are proved.

