prelude
import Init.Core

/-! Transporting a directed set mapping from a product to its level coordinates. -/

namespace OrdinalRay

universe u v w

/-- A free family of levels can be distributed injectively over all rows and
positions. Distinct positions then see neither direction of a covered edge,
including when they belong to different rows. -/
theorem independent_of_projected_slots {I : Type u} {K : Type v} {A : Type w}
    (edge out : (I × K) → (I × K) → Prop) (blocked : K → K → Prop)
    (cover : ∀ x y, edge x y → out x y ∨ out y x)
    (project : ∀ x y, out x y → blocked x.snd y.snd)
    (level : A → K) (free : ∀ x y, x ≠ y → ¬ blocked (level x) (level y))
    (slot : I × K → A) (injective : ∀ x y, slot x = slot y → x = y) :
    ∀ x y : I × K, x ≠ y → ¬ edge (x.fst, level (slot x)) (y.fst, level (slot y)) := by
  intro x y ne e
  have distinct : slot x ≠ slot y := fun h => ne (injective x y h)
  cases cover _ _ e with
  | inl f => exact free _ _ distinct (project _ _ f)
  | inr f => exact free _ _ (fun h => distinct h.symm) (project _ _ f)

/-- An injective choice of levels in the free family retains every position
inside an individual row. -/
theorem row_injective_of_slots {I : Type u} {K : Type v} {A : Type w}
    (level : A → K) (level_inj : ∀ x y, level x = level y → x = y)
    (slot : I × K → A) (slot_inj : ∀ x y, slot x = slot y → x = y)
    (i : I) : ∀ x y : K, level (slot (i,x)) = level (slot (i,y)) → x = y := by
  intro x y h
  exact congrArg Prod.snd (slot_inj _ _ (level_inj _ _ h))

end OrdinalRay

#print axioms OrdinalRay.independent_of_projected_slots
#print axioms OrdinalRay.row_injective_of_slots
