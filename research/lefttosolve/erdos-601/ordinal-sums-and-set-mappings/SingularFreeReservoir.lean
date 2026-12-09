import CountableMapFreeSet
import SingularCardinalLayers

/-! Full free rows and small outgoing neighborhoods for the singular recursion. -/

namespace OrdinalRay

open Set Cardinal Ordinal
open scoped Cardinal

/-- A full-size free row may be taken entirely inside any specified reservoir
of sufficient size when the row size has cofinality above aleph one. -/
theorem free_row_in_reservoir {V : Type} [LinearOrder V] [WellFoundedLT V]
    (m : Cardinal.{0}) (cof : ℵ₁ < m.ord.cof) (A : Set V) (large : m ≤ #A)
    (F : V → Set V) (small : ∀ x, (F x).Countable) :
    ∃ f : m.ord.ToType ↪ V, (∀ x, f x ∈ A) ∧
      ∀ x y, x ≠ y → f y ∉ F (f x) := by
  let restricted (x : A) : Set A := Subtype.val ⁻¹' F x.val
  have thin (x : A) : (restricted x).Countable := (small x.val).preimage Subtype.val_injective
  obtain ⟨B, size, apart⟩ := free_set_of_countable_map m large cof restricted thin
  obtain ⟨g⟩ := (Cardinal.le_def m.ord.ToType B).mp (by simpa using size)
  let f : m.ord.ToType ↪ V :=
    { toFun := fun x => (g x).val.val
      inj' := fun _ _ h => g.injective (Subtype.ext (Subtype.ext h)) }
  refine ⟨f, fun x => (g x).val.property, ?_⟩
  intro x y ne h
  apply apart _ (g x).property _ (g y).property _ h
  exact fun eq => ne (g.injective (Subtype.ext eq))

/-- A small row and all of its countable outgoing neighborhoods together still
have cardinal strictly below an uncountable target, without regularity. -/
theorem countable_row_deletion_small {V X : Type} (κ : Cardinal.{0}) (unc : ℵ₀ < κ)
    (short : #X < κ) (f : X → V) (F : V → Set V) (small : ∀ x, (F x).Countable) :
    #(⋃ x, insert (f x) (F (f x))) < κ := by
  have bound : (⨆ x, #(insert (f x) (F (f x)) : Set V)) ≤ ℵ₀ :=
    ciSup_le' (fun x => ((small (f x)).insert (f x)).le_aleph0)
  exact (Cardinal.mk_iUnion_le (fun x => insert (f x) (F (f x)))).trans_lt
    (Cardinal.mul_lt_of_lt unc.le short (bound.trans_lt unc))

end OrdinalRay

#print axioms OrdinalRay.free_row_in_reservoir
#print axioms OrdinalRay.countable_row_deletion_small
