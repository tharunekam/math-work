import InitialOrdinalBlockModels
import InitialOrderCopyInSubset

namespace OrdinalRay

open Set Cardinal Ordinal
open scoped Cardinal

/-- The range of each block embedding has precisely its declared cardinality. -/
theorem FiniteInitialPresentation.block_cardinality {X : Type} {r : X → X → Prop}
    (model : FiniteInitialPresentation X r) (i : model.Idx) :
    #(range (model.put i)) = model.size i := by
  calc
    #(range (model.put i)) = #((model.size i).ord.ToType) := Cardinal.mk_range_eq _ (model.put i).injective
    _ = _ := by simp

/-- A subset containing the full cardinality of each initial block contains a
copy of the entire presented order. -/
theorem FiniteInitialPresentation.order_copy_of_full_intersections {X : Type} {r : X → X → Prop}
    (model : FiniteInitialPresentation X r) (P : Set X)
    (full : ∀ i, #(range (model.put i)) ≤ #(P ∩ range (model.put i) : Set X)) :
    ∃ f : r ↪r r, ∀ x, f x ∈ P := by
  classical
  apply model.assemble P
  intro i
  let A := model.put i ⁻¹' P
  have eqImage : model.put i '' A = P ∩ range (model.put i) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hx,⟨x,rfl⟩⟩
    · rintro ⟨hy,⟨x,rfl⟩⟩
      exact ⟨x,hy,rfl⟩
  have bound : model.size i ≤ #A := calc
    model.size i = #(range (model.put i)) := (model.block_cardinality i).symm
    _ ≤ #(P ∩ range (model.put i) : Set X) := full i
    _ = #(model.put i '' A) := by rw [eqImage]
    _ = #A := Cardinal.mk_image_eq (model.put i).injective
  exact initial_order_copy_in_full_set (model.size i) A bound

end OrdinalRay

#print axioms OrdinalRay.FiniteInitialPresentation.block_cardinality
#print axioms OrdinalRay.FiniteInitialPresentation.order_copy_of_full_intersections
