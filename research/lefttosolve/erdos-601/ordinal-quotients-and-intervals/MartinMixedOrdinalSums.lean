import MixedUniformReservoirs
import Mathlib.Data.Sigma.Order

namespace OrdinalRay

open Set SimpleGraph Cardinal Ordinal
open scoped Cardinal

/-- A rayless graph on an ordered sum of possibly different regular initial
ordinals has an independent row-preserving copy of the entire sum under the
corresponding indexed Martin axiom. The row index order need not be well-founded. -/
theorem independent_copy_of_mixed_ordinal_sum {I : Type} [LinearOrder I]
    (V : I → Type) [∀ i, LinearOrder (V i)] [∀ i, WellFoundedLT (V i)]
    (κ : I → Cardinal) (reg : ∀ i, (κ i).IsRegular) (width : ∀ i, #I < κ i)
    (size : ∀ i, typeLT (V i) = (κ i).ord) (ma : MartinAxiomFor (Σ i, (κ i).ord.ToType))
    (G : SimpleGraph (Σₗ i, V i)) (rayless : ¬ HasRay G) :
    ∃ f : (Σₗ i, V i) → (Σₗ i, V i), StrictMono f ∧ G.IsIndepSet (Set.range f) ∧
      ∀ z, (ofLex (f z)).1 = (ofLex z).1 := by
  classical
  let row (i : I) (v : V i) : (Σₗ j, V j) := toLex (⟨i,v⟩ : Σ j, V j)
  have inj (i : I) : Function.Injective (row i) := sigma_mk_injective
  have rowCard (i : I) : #(V i) = κ i := by
    simpa only [Ordinal.card_type,Cardinal.card_ord] using congrArg Ordinal.card (size i)
  have big (i : I) : κ i ≤ #(Set.range (row i)) := by
    simpa only [Cardinal.lift_id,rowCard i] using (Cardinal.mk_range_eq_of_injective (inj i)).ge
  obtain ⟨S,ind,visit⟩ := independently_hit_mixed_regular_reservoirs κ reg width ma G rayless
    (fun i => Set.range (row i)) big
  let A (i : I) := {v : V i | row i v ∈ S}
  have large (i : I) : typeLT (V i) ≤ typeLT (A i) := by
    rw [size i]
    apply Cardinal.ord_le.mpr
    rw [Ordinal.card_type]
    have cover : S ∩ Set.range (row i) ⊆ row i '' A i := by
      rintro _ ⟨inside,v,rfl⟩
      exact ⟨v,inside,rfl⟩
    exact (visit i).trans ((Cardinal.mk_le_mk_of_subset cover).trans Cardinal.mk_image_le)
  let e (i : I) := (Ordinal.type_le_iff'.mp (large i)).some
  let f (z : Σₗ i, V i) := row (ofLex z).1 (e (ofLex z).1 (ofLex z).2).val
  have mono : StrictMono f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    change Sigma.Lex (· < ·) (fun i (a b : V i) => a < b) ⟨i,x⟩ ⟨j,y⟩ at h
    cases h with
    | left _ _ lt => exact Sigma.Lex.left _ _ lt
    | right _ _ lt => exact Sigma.Lex.right _ _ ((e _).map_rel_iff.mpr lt)
  refine ⟨f,mono,?_,fun _ => rfl⟩
  apply ind.mono
  rintro _ ⟨z,rfl⟩
  exact (e (ofLex z).1 (ofLex z).2).property

end OrdinalRay

#print axioms OrdinalRay.independent_copy_of_mixed_ordinal_sum
