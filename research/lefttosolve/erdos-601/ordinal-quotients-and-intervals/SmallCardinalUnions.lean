import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Tactic.GCongr

namespace OrdinalRay

open Cardinal Set
open scoped Cardinal

/-- A union of at most κ sets of size at most κ has size at most κ. -/
theorem mk_iUnion_le_infinite_cardinal {I X : Type} {κ : Cardinal.{0}} (infinite : ℵ₀ ≤ κ) (bound : #I ≤ κ) (S : I → Set X)
    (pieces : ∀ i, #(S i) ≤ κ) : #(⋃ i, S i) ≤ κ := by
  have upper : (⨆ i, #(S i)) ≤ κ := ciSup_le' pieces
  exact (Cardinal.mk_iUnion_le S).trans (calc
    #I * (⨆ i, #(S i)) ≤ κ * κ := by gcongr
    _ = κ := Cardinal.mul_eq_self infinite)

end OrdinalRay

#print axioms OrdinalRay.mk_iUnion_le_infinite_cardinal
