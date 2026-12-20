import FullSizeReservoirHitting

namespace OrdinalRay

open Set SimpleGraph Cardinal Ordinal
open scoped Cardinal

/-- Under the indexed Martin axiom, every rayless graph on a lexicographic
sum of fewer than κ blocks of type ord(κ) has a full-order-type independent
set. Edges may join different blocks and vertices may have arbitrary degree. -/
theorem full_ordinal_rows_of_martin {I V : Type} [LinearOrder I] [WellFoundedLT I]
    [LinearOrder V] [WellFoundedLT V] {κ : Cardinal} (reg : κ.IsRegular)
    (width : #I < κ) (ma : MartinAxiomFor (I × κ.ord.ToType)) (size : typeLT V = κ.ord)
    (G : SimpleGraph (I ×ₗ V)) (rayless : ¬ HasRay G) :
    ∃ S : Set (I ×ₗ V), G.IsIndepSet S ∧ typeLT S = typeLT (I ×ₗ V) := by
  classical
  let row (i : I) (v : V) : I ×ₗ V := toLex (i,v)
  have inj (i : I) : Function.Injective (row i) :=
    fun _ _ eq => congrArg (fun z : I ×ₗ V => (ofLex z).2) eq
  have widthV : #V = κ := by
    simpa only [Ordinal.card_type,Cardinal.card_ord] using congrArg Ordinal.card size
  have big (i : I) : κ ≤ #(Set.range (row i)) := by
    have h := Cardinal.mk_range_eq_of_injective (inj i)
    simpa only [Cardinal.lift_id, widthV] using h.ge
  obtain ⟨S,ind,visit⟩ := independently_hit_large_reservoirs_in_full_size reg width ma G rayless
    (fun i => Set.range (row i)) big
  let A (i : I) := {v : V | row i v ∈ S}
  have large (i : I) : typeLT V ≤ typeLT (A i) := by
    rw [size]
    apply Cardinal.ord_le.mpr
    rw [Ordinal.card_type]
    have cover : S ∩ Set.range (row i) ⊆ row i '' A i := by
      rintro _ ⟨inside,v,rfl⟩
      exact ⟨v,inside,rfl⟩
    exact (visit i).trans ((Cardinal.mk_le_mk_of_subset cover).trans Cardinal.mk_image_le)
  let e (i : I) := (Ordinal.type_le_iff'.mp (large i)).some
  let f (z : I ×ₗ V) : S :=
    ⟨row (ofLex z).1 (e (ofLex z).1 (ofLex z).2).val,(e (ofLex z).1 (ofLex z).2).property⟩
  have mono : StrictMono f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    change Prod.Lex (· < ·) (· < ·) (i,x) (j,y) at h
    cases h with
    | left _ _ ij => exact Prod.Lex.left _ _ ij
    | right _ xy => exact Prod.Lex.right _ ((e _).map_rel_iff.mpr xy)
  exact ⟨S,ind,(Ordinal.type_set_le S).antisymm
    (RelEmbedding.ofMonotone f (fun _ _ h => mono h)).ordinal_type_le⟩

end OrdinalRay

#print axioms OrdinalRay.full_ordinal_rows_of_martin
