module
public import Mathlib.Data.Nat.Prime.Defs

/-! Identify the natural-number Lucas checker's divisor criterion with Mathlib primality. -/
public section
namespace Extended53RoutePrimeDomain
/-- Mathlib's characterization, in the literal form emitted by the certificate checker. -/
theorem by_divisors_iff {p : Nat} :
    (1 < p ∧ ∀ r, r ∣ p → r = 1 ∨ r = p) ↔ Nat.Prime p :=
  Nat.prime_def.symm
end Extended53RoutePrimeDomain
