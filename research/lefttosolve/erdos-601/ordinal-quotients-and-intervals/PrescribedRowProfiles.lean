import FullRowProfileClassification

/-! # Independent row families with prescribed width profiles -/

namespace OrdinalRay

open Set Cardinal SimpleGraph
open scoped Cardinal

/-- The complete width criterion for forcing a full family of noninteracting rows. -/
noncomputable def fullRowCriterion {I : Type} (V : I → Type) : Prop := by
  classical
  exact if #I < ℵ₀ then {i : I | Nonempty (V i)}.Subsingleton
    else if #I = ℵ₀ then {i : I | IsEmpty (V i)}.Infinite ∨
      ∃ k : ℕ, {i | #(V i) = ((k+1 : ℕ) : Cardinal)}.Infinite
    else #({i | #(V i) < ℵ₀} : Set I) = #I ∨
      ∃ μ : Cardinal.{0}, ℵ₀ ≤ μ ∧ Order.succ μ < #I ∧
        #({i | #(V i) ≤ μ} : Set I) = #I

theorem full_row_criterion_iff {I : Type} (V : I → Type) :
    (∀ G : SimpleGraph (Sigma V), ¬ HasRay G →
      ∃ S : Set I, #S = #I ∧ (dependentRowInteraction G).IsIndepSet S) ↔ fullRowCriterion V := by
  classical
  rcases lt_trichotomy (#I) ℵ₀ with small | eq | large
  · let _ : Finite I := Cardinal.lt_aleph0_iff_finite.mp small
    simpa [fullRowCriterion,small] using finite_full_row_profile_iff V
  · simpa [fullRowCriterion,eq] using countable_full_row_profile_iff V eq
  · simpa [fullRowCriterion,large.not_gt,large.ne.symm] using uncountable_full_row_profile_iff V large

/-- For any prescribed set of rows, forcing an independent subfamily of its
full cardinality depends only on the vertex types of the rows in that set. -/
theorem prescribed_full_row_profile_iff {I : Type} (V : I → Type) (J : Set I) :
    (∀ G : SimpleGraph (Sigma V), ¬ HasRay G → ∃ S : Set I,
      S ⊆ J ∧ #S = #J ∧ (dependentRowInteraction G).IsIndepSet S) ↔
    fullRowCriterion (fun j : J => V j.val) := by
  classical
  let inc : J ↪ I := ⟨Subtype.val,Subtype.val_injective⟩
  rw [← full_row_criterion_iff]
  constructor
  · intro force K rk
    let f : (Σ j : J, V j.val) ↪ Sigma V := ⟨fun z => ⟨z.1.val,z.2⟩,by
      rintro ⟨i,x⟩ ⟨j,y⟩ h
      have ij : i = j := Subtype.ext (congrArg Sigma.fst h)
      subst j
      exact congrArg (Sigma.mk i) (eq_of_heq (Sigma.mk.inj h).2)⟩
    obtain ⟨S,sub,full,ind⟩ := force (K.map f) (rayless_map_embedding f K rk)
    let B := inc ⁻¹' S
    have img : inc '' B = S := by
      ext i
      constructor
      · rintro ⟨j,hj,rfl⟩; exact hj
      · intro hi; exact ⟨⟨i,sub hi⟩,hi,rfl⟩
    have eq : #(inc '' B) = #S := by rw [img]
    refine ⟨B,(Cardinal.mk_image_eq inc.injective).symm.trans (eq.trans full),?_⟩
    rintro i hi j hj diff ⟨_,x,y,edge⟩
    have ne : inc i ≠ inc j := fun h => diff (inc.injective h)
    exact ind hi hj ne ⟨ne,x,y,(SimpleGraph.map_adj f K _ _).mpr ⟨⟨i,x⟩,⟨j,y⟩,edge,rfl,rfl⟩⟩
  · intro force G ray
    obtain ⟨K,rk,cross⟩ := restrict_row_interactions inc G ray
    obtain ⟨B,full,ind⟩ := force K rk
    refine ⟨inc '' B,?_,(Cardinal.mk_image_eq inc.injective).trans full,?_⟩
    · rintro _ ⟨i,_,rfl⟩; exact i.property
    · rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ ne edge
      exact ind hi hj (fun h => ne (congrArg inc h)) (cross ▸ edge)

end OrdinalRay

#print axioms OrdinalRay.fullRowCriterion
#print axioms OrdinalRay.full_row_criterion_iff
#print axioms OrdinalRay.prescribed_full_row_profile_iff
