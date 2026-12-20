import CardinalOrdinalBlocks
import LocallyCountableOrdinals

/-! # Attaching a small positive tail to ordinal rows -/

namespace OrdinalRay

open Cardinal Ordinal Erdos601 Set SimpleGraph
open scoped Cardinal

/-- A positive tail of size below κ can be joined to arbitrary κ-sized rows in a graph preserving small neighborhood unions. -/
theorem small_neighborhood_blocks_with_tail {I V Y : Type} [LinearOrder I] [WellFoundedLT I]
    [LinearOrder V] [WellFoundedLT V] [LinearOrder Y] [WellFoundedLT Y]
    {κ : Cardinal.{0}} (infinite : ℵ₀ ≤ κ) (shortTail : #Y < κ)
    (size : typeLT V = κ.ord) (good : HasPathOrIndepSetOfType (typeLT Y))
    (G : SimpleGraph ((I ×ₗ V) ⊕ₗ Y)) (closed : SmallNeighborhoodUnions κ G)
    (noRay : ¬ HasRay G) : typeLT ((I ×ₗ V) ⊕ₗ Y) ∈ independentSpectrum G := by
  let l : (I ×ₗ V) → ((I ×ₗ V) ⊕ₗ Y) := fun x => toLex (Sum.inl x)
  let r : Y → ((I ×ₗ V) ⊕ₗ Y) := fun y => toLex (Sum.inr y)
  have lm : StrictMono l := fun _ _ h => Sum.Lex.inl h
  have rm : StrictMono r := fun _ _ h => Sum.Lex.inr h
  let F := l ⁻¹' (⋃ y : Y, G.neighborSet (r y))
  have unionSmall : #(⋃ y : Y, G.neighborSet (r y)) < κ := by
    have cover : (⋃ y : Y, G.neighborSet (r y)) ⊆ ⋃ v : Set.range r, G.neighborSet v.val := by
      intro x hx
      obtain ⟨y, edge⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨⟨r y,y,rfl⟩,edge⟩
    exact (Cardinal.mk_le_mk_of_subset cover).trans_lt (closed _ (Cardinal.mk_range_le.trans_lt shortTail))
  have tiny : #F < κ := (Cardinal.mk_preimage_of_injective l _ lm.injective).trans_lt unionSmall
  obtain ⟨A, freeA, avoid, fullA⟩ := full_cardinal_rows_avoiding infinite size (G.comap l)
    (smallNeighborhoodUnions_comap G closed l lm.injective) F tiny
  obtain ⟨B, freeB, fullB⟩ := positive_mem_independentSpectrum (G.comap r)
    (rayless_comap G noRay r rm.injective) le_rfl good
  have before : ∀ x ∈ l '' A, ∀ y ∈ r '' B, x < y := by
    rintro _ ⟨a,_,rfl⟩ _ ⟨b,_,rfl⟩
    exact Sum.Lex.sep a b
  refine ⟨l '' A ∪ r '' B, (isIndepSet_iff G).mpr ?_, ?_⟩
  · rintro _ (⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩) _ (⟨b,hb,rfl⟩ | ⟨b,hb,rfl⟩) ne edge
    · exact freeA ha hb (fun eq => ne (congrArg l eq)) edge
    · exact Set.disjoint_left.mp avoid ha (Set.mem_iUnion.mpr ⟨b,edge.symm⟩)
    · exact Set.disjoint_left.mp avoid hb (Set.mem_iUnion.mpr ⟨a,edge⟩)
    · exact freeB ha hb (fun eq => ne (congrArg r eq)) edge
  · rw [OMA.Erdos601EHM.typeLT_union_le_add before, OMA.Erdos601EHM.typeLT_image_strictMono lm,
      OMA.Erdos601EHM.typeLT_image_strictMono rm, fullA, fullB, OMA.Erdos601EHM.typeLT_sumLex]

/-- Unrestricted positivity at the remainder modulo ord(κ) suffices at α for every graph preserving small neighborhood unions. -/
theorem small_neighborhood_partition_of_remainder {κ : Cardinal.{0}} (infinite : ℵ₀ ≤ κ) (α : Ordinal.{0})
    (tail : HasPathOrIndepSetOfType (α % κ.ord))
    (G : SimpleGraph α.ToType) (closed : SmallNeighborhoodUnions κ G) :
    HasRay G ∨ ∃ S : Set α.ToType, G.IsIndepSet S ∧ typeLT S = α := by
  classical
  by_cases noRay : HasRay G
  · exact Or.inl noRay
  right
  let γ := α / κ.ord
  let δ := α % κ.ord
  have split : κ.ord * γ + δ = α := Ordinal.div_add_mod _ _
  have pos : 0 < κ.ord := Ordinal.omega0_pos.trans_le (by simpa only [← Cardinal.ord_aleph0] using Cardinal.ord_le_ord.mpr infinite)
  have small : δ < κ.ord := Ordinal.mod_lt _ pos.ne'
  have cardTail : #δ.ToType < κ := by simpa only [Cardinal.mk_toType] using Cardinal.lt_ord.mp small
  let X := (γ.ToType ×ₗ (κ.ord : Ordinal.{0}).ToType) ⊕ₗ δ.ToType
  have size : typeLT X = α := by
    change typeLT ((γ.ToType ×ₗ (κ.ord : Ordinal.{0}).ToType) ⊕ₗ δ.ToType) = α
    simpa only [OMA.Erdos601EHM.typeLT_sumLex, OMA.Erdos601EHM.typeLT_prodLex, Ordinal.type_toType] using split
  obtain ⟨e⟩ := OMA.Erdos601EHM.exists_orderIso_toType size
  have model : typeLT X ∈ independentSpectrum (G.comap e) :=
    small_neighborhood_blocks_with_tail infinite cardTail (Ordinal.type_toType _) (by simpa only [Ordinal.type_toType] using tail)
      (G.comap e) (smallNeighborhoodUnions_comap G closed e e.injective) (rayless_comap G noRay e e.injective)
  have actual := spectrum_comap_subset G e e.strictMono model
  obtain ⟨S, free, full⟩ := actual
  exact ⟨S, free, full.trans size⟩

end OrdinalRay

#print axioms OrdinalRay.small_neighborhood_blocks_with_tail
#print axioms OrdinalRay.small_neighborhood_partition_of_remainder
