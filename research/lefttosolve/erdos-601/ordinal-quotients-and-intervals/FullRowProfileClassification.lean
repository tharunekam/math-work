import InfiniteWidthFullFamilies

/-! # Classification of full families of independent rows -/

namespace OrdinalRay

open Set Cardinal SimpleGraph
open scoped Cardinal

/-- Full-size independence descends to every prescribed subfamily whose
omitted indices have smaller cardinality. -/
theorem full_family_restrict_small_complement {I : Type} {V : I → Type}
    (inf : ℵ₀ ≤ #I) (J : Set I) (few : #(Jᶜ : Set I) < #I)
    (force : ∀ G : SimpleGraph (Sigma V), ¬ HasRay G →
      ∃ S : Set I, #S = #I ∧ (dependentRowInteraction G).IsIndepSet S) :
    #J = #I ∧ ∀ K : SimpleGraph (Σ j : J, V j.val), ¬ HasRay K →
      ∃ B : Set J, #B = #J ∧ (dependentRowInteraction K).IsIndepSet B := by
  classical
  let inc : J ↪ I := ⟨Subtype.val,Subtype.val_injective⟩
  have keep (A : Set I) (large : #I ≤ #A) : #I ≤ #(inc ⁻¹' A : Set J) := by
    have into : A \ Jᶜ ⊆ inc '' (inc ⁻¹' A) := by
      intro i hi
      have ij : i ∈ J := by simpa using hi.2
      exact ⟨⟨i,ij⟩,hi.1,rfl⟩
    exact (large_after_deletion (#I) inf A Jᶜ large few).trans
      ((Cardinal.mk_le_mk_of_subset into).trans_eq (Cardinal.mk_image_eq inc.injective))
  have size : #J = #I := le_antisymm (Cardinal.mk_set_le J) (by
    simpa using keep Set.univ (by simp))
  refine ⟨size,?_⟩
  intro K ray
  let f : (Σ j : J, V j.val) ↪ Sigma V := ⟨fun z => ⟨z.1.val,z.2⟩,by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have eq : i = j := Subtype.ext (congrArg Sigma.fst h)
    subst j
    exact congrArg (Sigma.mk i) (eq_of_heq (Sigma.mk.inj h).2)⟩
  obtain ⟨S,full,ind⟩ := force (K.map f) (rayless_map_embedding f K ray)
  refine ⟨inc ⁻¹' S,le_antisymm (Cardinal.mk_set_le _) (size.trans_le (keep S full.ge)),?_⟩
  rintro i hi j hj diff ⟨_,x,y,edge⟩
  have ne : inc i ≠ inc j := fun eq => diff (inc.injective eq)
  exact ind hi hj ne ⟨ne,x,y,(SimpleGraph.map_adj f K _ _).mpr ⟨⟨i,x⟩,⟨j,y⟩,edge,rfl,rfl⟩⟩

/-- At uncountable cardinalities, arbitrary rows force full-cardinality
independence exactly if the finite rows alone have full cardinality, or some
infinite bound μ below the successor threshold covers a full family. -/
theorem uncountable_full_row_profile_iff {I : Type} (V : I → Type) (unc : ℵ₀ < #I) :
    (∀ G : SimpleGraph (Sigma V), ¬ HasRay G →
      ∃ S : Set I, #S = #I ∧ (dependentRowInteraction G).IsIndepSet S) ↔
    #({i | #(V i) < ℵ₀} : Set I) = #I ∨
    ∃ μ : Cardinal.{0}, ℵ₀ ≤ μ ∧ Order.succ μ < #I ∧ #({i | #(V i) ≤ μ} : Set I) = #I := by
  classical
  let F := {i | #(V i) < ℵ₀}
  constructor
  · intro force
    by_cases many : #F = #I
    · exact Or.inl many
    right
    let J := Fᶜ
    have small : #(Jᶜ : Set I) < #I := by
      simpa [J] using lt_of_le_of_ne (Cardinal.mk_set_le F) many
    obtain ⟨sz,localForce⟩ := full_family_restrict_small_complement unc.le J small force
    have width (j : J) : ℵ₀ ≤ #(V j.val) := le_of_not_gt j.property
    rcases (infinite_width_full_family_iff (fun j : J => V j.val) width).mp localForce with
      tiny | ⟨μ,inf,big,full⟩
    · exact ((Cardinal.one_le_aleph0.trans_lt unc).not_ge (sz ▸ tiny)).elim
    · let A := {j : J | #(V j.val) ≤ μ}
      let t : A ↪ {i | #(V i) ≤ μ} := ⟨fun j => ⟨j.val.val,j.property⟩,fun x y h =>
        Subtype.ext (Subtype.ext (congrArg (fun i : {i | #(V i) ≤ μ} => i.val) h))⟩
      exact ⟨μ,inf,big.trans_eq sz,le_antisymm (Cardinal.mk_set_le _)
        ((full.trans sz).symm.trans_le (Cardinal.mk_le_of_injective t.injective))⟩
  · rintro (many | ⟨μ,inf,big,full⟩) G ray
    · let e : F ↪ I := ⟨Subtype.val,Subtype.val_injective⟩
      let _ (j : F) : Fintype (V (e j)) := @Fintype.ofFinite _ (Cardinal.lt_aleph0_iff_finite.mp j.property)
      obtain ⟨K,rk,cross⟩ := restrict_row_interactions e G ray
      obtain ⟨A,_,sz,ind⟩ := full_independent_finite_rows K rk Set.univ (by simpa [F,many] using unc)
      have size : #A = #F := by simpa using sz
      refine ⟨e '' A,(Cardinal.mk_image_eq e.injective).trans (size.trans many),?_⟩
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ne edge
      exact ind hx hy (fun eq => ne (congrArg e eq)) (cross ▸ edge)
    · obtain ⟨A,_,sz,ind⟩ := bounded_prescribed_rows_independent μ inf
        {i | #(V i) ≤ μ} (fun _ h => h) (big.trans_eq full.symm) G ray
      exact ⟨A,sz.trans full,ind⟩

/-- At countably infinite index cardinality, repeated empty rows or a
repeated positive finite size are exactly the ways to force a full family. -/
theorem countable_full_row_profile_iff {I : Type} (V : I → Type) (size : #I = ℵ₀) :
    (∀ G : SimpleGraph (Sigma V), ¬ HasRay G →
      ∃ S : Set I, #S = #I ∧ (dependentRowInteraction G).IsIndepSet S) ↔
    {i : I | IsEmpty (V i)}.Infinite ∨
      ∃ k : ℕ, {i | #(V i) = ((k+1 : ℕ) : Cardinal)}.Infinite := by
  constructor
  · intro force
    have seq (G : SimpleGraph (Sigma V)) (ray : ¬ HasRay G) :
        ∃ S : Set I, S.Infinite ∧ (dependentRowInteraction G).IsIndepSet S := by
      obtain ⟨S,full,ind⟩ := force G ray
      exact ⟨S,fun small => (Cardinal.lt_aleph0_iff_set_finite.mpr small).ne (full.trans size),ind⟩
    rcases (infinite_independent_row_profile_iff V).mp seq with empty | finite | ⟨μ,inf,big⟩
    · exact Or.inl empty
    · exact Or.inr finite
    · exact ((inf.trans (Order.le_succ μ)).not_gt (big.trans_le ((Cardinal.mk_set_le _).trans_eq size))).elim
  · intro h G ray
    obtain ⟨S,many,ind⟩ := (infinite_independent_row_profile_iff V).mpr
      (h.elim Or.inl (fun a => Or.inr (Or.inl a))) G ray
    exact ⟨S,le_antisymm (Cardinal.mk_set_le _) (size.trans_le
      (le_of_not_gt (fun small => many (Cardinal.lt_aleph0_iff_set_finite.mp small)))),ind⟩

/-- On finitely many indices a full family is forced exactly when at most
one row is inhabited. Two inhabited rows can otherwise be made to cross. -/
theorem finite_full_row_profile_iff {I : Type} [Finite I] (V : I → Type) :
    (∀ G : SimpleGraph (Sigma V), ¬ HasRay G →
      ∃ S : Set I, #S = #I ∧ (dependentRowInteraction G).IsIndepSet S) ↔
    {i : I | Nonempty (V i)}.Subsingleton := by
  classical
  constructor
  · intro force
    have few (k : ℕ) : {i | #(V i) = ((k+1 : ℕ) : Cardinal)}.Finite := Set.toFinite _
    have bound (μ : Cardinal.{0}) (inf : ℵ₀ ≤ μ) : #({i | #(V i) = μ} : Set I) ≤ Order.succ μ :=
      (Cardinal.lt_aleph0_iff_set_finite.mpr (Set.toFinite _)).le.trans (inf.trans (Order.le_succ μ))
    obtain ⟨G,ray,cross⟩ := realize_complete_nonempty_rows V few bound
    obtain ⟨S,full,ind⟩ := force G ray
    let e : I ≃ S := (Cardinal.eq.mp full.symm).some
    have onto : Function.Surjective (Subtype.val ∘ e) :=
      Finite.surjective_of_injective (Subtype.val_injective.comp e.injective)
    have all (i : I) : i ∈ S := by obtain ⟨x,hx⟩ := onto i; exact hx ▸ (e x).property
    intro i hi j hj
    by_contra ne
    exact ind (all i) (all j) ne (cross i j ne hi hj)
  · intro one G _
    refine ⟨Set.univ,by simp,?_⟩
    rintro i _ j _ ne ⟨_,x,y,_⟩
    exact ne (one (show i ∈ {a | Nonempty (V a)} from ⟨x⟩) (show j ∈ {a | Nonempty (V a)} from ⟨y⟩))

end OrdinalRay

#print axioms OrdinalRay.full_family_restrict_small_complement
#print axioms OrdinalRay.uncountable_full_row_profile_iff
#print axioms OrdinalRay.countable_full_row_profile_iff
#print axioms OrdinalRay.finite_full_row_profile_iff
