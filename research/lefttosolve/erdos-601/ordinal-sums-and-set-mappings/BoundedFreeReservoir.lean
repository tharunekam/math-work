import BoundedMapFreeSet
import SingularCardinalLayers

/-! Free rows and deletion bounds for uniformly bounded set maps. -/

namespace OrdinalRay

open Set Cardinal Ordinal
open scoped Cardinal

/-- A full-size free row may be taken entirely inside any specified reservoir
of sufficient size when its cofinality is above the successor of the degree bound. -/
theorem free_row_of_bounded_map {V : Type} [LinearOrder V] [WellFoundedLT V]
    (μ m : Cardinal.{0}) (infinite : ℵ₀ ≤ μ) (cof : Order.succ μ < m.ord.cof) (A : Set V) (large : m ≤ #A)
    (F : V → Set V) (small : ∀ x, #(F x) ≤ μ) :
    ∃ f : m.ord.ToType ↪ V, (∀ x, f x ∈ A) ∧
      ∀ x y, x ≠ y → f y ∉ F (f x) := by
  let restricted (x : A) : Set A := Subtype.val ⁻¹' F x.val
  have thin (x : A) : #(restricted x) ≤ μ :=
    (Cardinal.mk_preimage_of_injective (Subtype.val : A → V) (F x.val) Subtype.val_injective).trans (small x.val)
  obtain ⟨B, size, apart⟩ := free_set_of_bounded_map μ m infinite large cof restricted thin
  obtain ⟨g⟩ := (Cardinal.le_def m.ord.ToType B).mp (by simpa using size)
  let f : m.ord.ToType ↪ V :=
    { toFun := fun x => (g x).val.val
      inj' := fun _ _ h => g.injective (Subtype.ext (Subtype.ext h)) }
  refine ⟨f, fun x => (g x).val.property, ?_⟩
  intro x y ne h
  apply apart _ (g x).property _ (g y).property _ h
  exact fun eq => ne (g.injective (Subtype.ext eq))

/-- The vertices of a short row and the images of all of them occupy less than κ. -/
theorem bounded_row_deletion_small {V X : Type} (μ κ : Cardinal.{0})
    (infinite : ℵ₀ ≤ μ) (degree : μ < κ) (short : #X < κ)
    (f : X → V) (F : V → Set V) (small : ∀ x, #(F x) ≤ μ) :
    #(⋃ x, insert (f x) (F (f x))) < κ := by
  have bound : (⨆ x, #(insert (f x) (F (f x)) : Set V)) ≤ μ :=
    ciSup_le' (fun x => Cardinal.mk_insert_le.trans
      (Cardinal.add_le_of_le infinite (small (f x)) (Cardinal.one_le_aleph0.trans infinite)))
  exact (Cardinal.mk_iUnion_le (fun x => insert (f x) (F (f x)))).trans_lt
    (Cardinal.mul_lt_of_lt (infinite.trans degree.le) short (bound.trans_lt degree))

end OrdinalRay

#print axioms OrdinalRay.free_row_of_bounded_map
#print axioms OrdinalRay.bounded_row_deletion_small
