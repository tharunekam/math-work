import CardinalRemainderClassification

/-! # Localizing obstructions in ordinal suborders -/

namespace OrdinalRay

open Cardinal Ordinal Erdos601 SimpleGraph Set
open scoped Cardinal

/-- Every counterexample on a final block of an ordinal sum can be
localized to an upper set of exactly the type of that block. All
vertices preceding it are isolated. -/
theorem localized_counterexample_of_negative_tail (a b : Ordinal.{0}) (bad : ¬ HasPathOrIndepSetOfType b) :
    ∃ (H : SimpleGraph (a+b).ToType) (B : Set (a+b).ToType), IsUpperSet B ∧ typeLT B = b ∧
      (∀ x y, H.Adj x y → x ∈ B ∧ y ∈ B) ∧ ¬ HasRay H ∧ (a+b) ∉ independentSpectrum H := by
  classical
  obtain ⟨G, neg⟩ := Classical.not_forall.mp bad
  let X := a.ToType ⊕ₗ b.ToType
  have size : typeLT X = a+b := by
    rw [OMA.Erdos601EHM.typeLT_sumLex, Ordinal.type_toType, Ordinal.type_toType]
  obtain ⟨e⟩ := OMA.Erdos601EHM.exists_orderIso_toType size
  let r : b.ToType ↪ X := ⟨fun y => toLex (Sum.inr y), fun _ _ h => Sum.inr.inj h⟩
  let embed (u : b.ToType) := e (r u)
  have mono : StrictMono embed := e.strictMono.comp (fun _ _ h => Sum.Lex.inr h)
  let B := embed '' (Set.univ : Set b.ToType)
  let H := (isolatedPrefixGraph a.ToType G).comap e.symm
  refine ⟨H,B,?_,?_,?_,?_,?_⟩
  · have up (u : b.ToType) (y : X) (le : r u ≤ y) : ∃ v, r v = y := by
      cases y with
      | inl v => exact ((show toLex (Sum.inl v : a.ToType ⊕ b.ToType) < r u from Sum.Lex.sep v u).not_ge le).elim
      | inr v => exact ⟨v,rfl⟩
    rintro _ y le ⟨u,_,rfl⟩
    have bound : r u ≤ e.symm y := e.le_iff_le.mp (by simpa only [e.apply_symm_apply] using le)
    obtain ⟨v,eq⟩ := up u _ bound
    exact ⟨v,Set.mem_univ _, (congrArg e eq).trans (e.apply_symm_apply y)⟩
  · exact (OMA.Erdos601EHM.typeLT_image_strictMono mono _).trans
      (OMA.Erdos601EHM.typeLT_univ.trans (Ordinal.type_toType b))
  · intro x y edge
    obtain ⟨u,v,_,hx,hy⟩ := (SimpleGraph.map_adj r G (e.symm x) (e.symm y)).mp edge
    exact ⟨⟨u,Set.mem_univ _,(congrArg e hx).trans (e.apply_symm_apply x)⟩,
      ⟨v,Set.mem_univ _,(congrArg e hy).trans (e.apply_symm_apply y)⟩⟩
  · apply rayless_comap _ _ e.symm e.symm.injective
    exact fun ray => neg (Or.inl ((hasRay_map_embedding_iff G r).mp ray))
  · intro full
    have extended := spectrum_comap_subset (isolatedPrefixGraph a.ToType G) e.symm e.symm.strictMono full
    have fullX : typeLT X ∈ independentSpectrum (isolatedPrefixGraph a.ToType G) := by rwa [size]
    obtain ⟨S,free,eq⟩ := (isolated_prefix_full_iff (X := a.ToType) G).mp fullX
    exact neg (Or.inr ⟨S,free,eq.trans (Ordinal.type_toType b)⟩)

/-- Every failure for graphs with small unions of neighborhoods already
occurs on the final remainder, with no edges outside that terminal block. -/
theorem localized_counterexample_of_small_neighborhood_failure {κ : Cardinal.{0}}
    (infinite : ℵ₀ ≤ κ) (α : Ordinal.{0}) (bad : ¬ SmallNeighborhoodPartition κ α) :
    ∃ (H : SimpleGraph α.ToType) (B : Set α.ToType), IsUpperSet B ∧ typeLT B = α % κ.ord ∧
      (∀ x y, H.Adj x y → x ∈ B ∧ y ∈ B) ∧ ¬ HasRay H ∧ α ∉ independentSpectrum H := by
  have tail := (small_neighborhood_partition_iff_remainder infinite α).not.mp bad
  let Q (θ : Ordinal.{0}) : Prop := ∃ (H : SimpleGraph θ.ToType) (B : Set θ.ToType),
    IsUpperSet B ∧ typeLT B = α % κ.ord ∧
    (∀ x y, H.Adj x y → x ∈ B ∧ y ∈ B) ∧ ¬ HasRay H ∧ θ ∉ independentSpectrum H
  exact (congrArg Q (Ordinal.div_add_mod α κ.ord)).mp
    (localized_counterexample_of_negative_tail (κ.ord * (α / κ.ord)) (α % κ.ord) tail)

end OrdinalRay

#print axioms OrdinalRay.localized_counterexample_of_negative_tail
#print axioms OrdinalRay.localized_counterexample_of_small_neighborhood_failure
