import Mathlib.SetTheory.Cardinal.Ordinal

namespace OrdinalRay

open Ordinal Cardinal
open scoped Cardinal

universe u

/-- A proper prefix of a multiple of a nonzero additively principal ordinal
stays below that multiple after any tail smaller than the principal ordinal. -/
theorem small_tail_below_multiple {κ γ a b : Ordinal.{u}}
    (closed : Ordinal.IsPrincipal (· + ·) κ) (ha : a < κ * γ) (hb : b < κ) :
    a + b < κ * γ := by
  obtain ⟨q, hq, r, hr, rfl⟩ := Ordinal.lt_mul_iff.mp ha
  calc
    κ * q + r + b = κ * q + (r + b) := add_assoc _ _ _
    _ < κ * q + κ := add_lt_add_right (closed hr hb) _
    _ = κ * Order.succ q := (Ordinal.mul_succ _ _).symm
    _ ≤ κ * γ := mul_le_mul_right (Order.succ_le_iff.mpr hq) _

/-- A decomposition with a short right component reaches the given multiple
only if its left component already reaches the entire multiple. -/
theorem left_full_of_short_tail {κ γ a b : Ordinal.{u}}
    (closed : Ordinal.IsPrincipal (· + ·) κ) (hb : b < κ)
    (large : κ * γ ≤ a + b) : κ * γ ≤ a := by
  exact le_of_not_gt fun h => (small_tail_below_multiple closed h hb).not_ge large

end OrdinalRay

#print axioms OrdinalRay.small_tail_below_multiple
#print axioms OrdinalRay.left_full_of_short_tail
