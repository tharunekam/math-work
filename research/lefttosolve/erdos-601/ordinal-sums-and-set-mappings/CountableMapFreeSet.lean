import CountableMapColoring
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Pigeonhole

/-! A full-size free subset for countable set mappings above cofinality omega one. -/

namespace OrdinalRay

open Cardinal Set
open scoped Cardinal

universe u

/-- A countable-valued set mapping on a well-order admits a free subset of
cardinality at least κ whenever the cofinality of κ exceeds aleph one.
Fixed points of the mapping are allowed. -/
theorem free_set_of_countable_map {V : Type u} [LinearOrder V] [WellFoundedLT V]
    (κ : Cardinal.{u}) (large : κ ≤ #V) (cof : ℵ₁ < κ.ord.cof)
    (F : V → Set V) (small : ∀ x, (F x).Countable) :
    ∃ A : Set V, κ ≤ #A ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → y ∉ F x := by
  let C := (ℵ₁ : Cardinal.{u}).ord.ToType
  have sizeC : #C = ℵ₁ := by simp [C]
  let _ : Uncountable C := Cardinal.aleph0_lt_mk_iff.mp (by
    rw [sizeC]
    exact Cardinal.aleph0_lt_aleph_one)
  obtain ⟨color, proper⟩ := color_countable_set_map F small C
  have palette : #(C × ℕ) = ℵ₁ := by
    rw [Cardinal.mk_prod, Cardinal.lift_uzero, Cardinal.mk_nat, Cardinal.lift_aleph0, sizeC]
    exact Cardinal.mul_eq_left Cardinal.aleph0_lt_aleph_one.le Cardinal.aleph0_lt_aleph_one.le
      Cardinal.aleph0_ne_zero
  have inf : ℵ₀ ≤ κ := Cardinal.aleph0_lt_aleph_one.le.trans
    (cof.le.trans (Ordinal.cof_ord_le κ))
  obtain ⟨c, hc⟩ := Cardinal.infinite_pigeonhole_card color κ large inf (by rwa [palette])
  refine ⟨color ⁻¹' {c}, hc, ?_⟩
  intro x hx y hy xy edge
  change color x = c at hx
  change color y = c at hy
  exact proper x y xy edge (hx.trans hy.symm)

end OrdinalRay

#print axioms OrdinalRay.free_set_of_countable_map
