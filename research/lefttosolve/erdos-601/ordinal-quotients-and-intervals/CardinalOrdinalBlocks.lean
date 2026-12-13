import CardinalGraphRows
import LocallyCountableOrdinalBlocks

/-! # Independent subsets of ordinal blocks outside small sets -/

namespace OrdinalRay

open Cardinal Ordinal Set SimpleGraph
open scoped Cardinal

/-- A well-order assembled from any number of ord(κ)-sized rows has a
full independent subset outside any set of fewer than κ vertices, whenever
its graph preserves small neighborhood unions. κ may be singular. -/
theorem full_cardinal_rows_avoiding {I V : Type} [LinearOrder I] [WellFoundedLT I]
    [LinearOrder V] [WellFoundedLT V] {κ : Cardinal.{0}} (infinite : ℵ₀ ≤ κ)
    (size : typeLT V = κ.ord) (G : SimpleGraph (I ×ₗ V)) (closed : SmallNeighborhoodUnions κ G)
    (F : Set (I ×ₗ V)) (smallF : #F < κ) :
    ∃ S : Set (I ×ₗ V), G.IsIndepSet S ∧ Disjoint S F ∧ typeLT S = typeLT (I ×ₗ V) := by
  have width : #V = κ := by
    simpa only [Ordinal.card_type, Cardinal.card_ord] using congrArg Ordinal.card size
  obtain ⟨P, free, frequent⟩ := simultaneous_all_cardinal_rows infinite width G closed
  let S := P \ F
  have inc : S ⊆ P := fun _ hx => hx.1
  refine ⟨S, (isIndepSet_iff G).mpr (fun _ hx _ hy ne => (isIndepSet_iff G).mp free (inc hx) (inc hy) ne),
    Set.disjoint_left.mpr (fun _ hs hf => hs.2 hf), le_antisymm (Ordinal.type_set_le S) ?_⟩
  rw [OMA.Erdos601EHM.typeLT_prodLex, size]
  apply mul_type_le_of_large_rows
  intro i
  let f : V → I ×ₗ V := fun v => toLex (i,v)
  have inj : Function.Injective f := fun _ _ eq => congrArg (fun z : I ×ₗ V => (ofLex z).2) eq
  let A := f ⁻¹' S
  let B := f ⁻¹' F
  have smallB : #B < κ := (Cardinal.mk_preimage_of_injective f F inj).trans_lt smallF
  apply Cardinal.ord_le.mpr
  rw [Ordinal.card_type]
  apply le_of_not_gt
  intro smallA
  have cover : f ⁻¹' P ⊆ A ∪ B := by
    intro x hx
    by_cases inF : f x ∈ F
    · exact Or.inr inF
    · exact Or.inl ⟨hx,inF⟩
  exact ((Cardinal.mk_le_mk_of_subset cover).trans_lt ((Cardinal.mk_union_le A B).trans_lt
    (Cardinal.add_lt_of_lt infinite smallA smallB))).not_ge (frequent i)

end OrdinalRay

#print axioms OrdinalRay.full_cardinal_rows_avoiding
