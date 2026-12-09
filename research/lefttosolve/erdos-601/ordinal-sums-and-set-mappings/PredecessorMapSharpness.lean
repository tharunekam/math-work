import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Ordinal.Arithmetic

/-! The strict gap at the successor cardinal in the bounded-degree free-set theorem is necessary. -/

namespace OrdinalRay

open Set Cardinal Ordinal
open scoped Cardinal

universe u

/-- At μ⁺, send each point to all its predecessors. Every image has cardinality
at most μ, but any two distinct points are connected in one direction. -/
theorem predecessor_map_at_successor (μ : Cardinal.{u}) :
    ∃ F : (Order.succ μ).ord.ToType → Set (Order.succ μ).ord.ToType,
      (∀ x, #(F x) ≤ μ) ∧
      ∀ A : Set (Order.succ μ).ord.ToType,
        (∀ x ∈ A, ∀ y ∈ A, x ≠ y → y ∉ F x) → A.Subsingleton := by
  refine ⟨fun x => Set.Iio x, ?_, ?_⟩
  · intro x
    have short := Cardinal.mk_Iio_lt x
      (by change (#(Order.succ μ).ord.ToType).ord = typeLT (Order.succ μ).ord.ToType
          simp)
    have bound : #(Set.Iio x) < Order.succ μ := by
      simpa only [Cardinal.mk_toType, Cardinal.card_ord] using short
    exact Order.lt_succ_iff.mp bound
  · intro A free x hx y hy
    rcases lt_trichotomy x y with h | h | h
    · exact (free y hy x hx h.ne' h).elim
    · exact h
    · exact (free x hx y hy h.ne' h).elim

end OrdinalRay

#print axioms OrdinalRay.predecessor_map_at_successor
