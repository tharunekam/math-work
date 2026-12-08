import Mathlib

open scoped BigOperators
open Finset Classical

namespace E138Regularity.PhysicalProbeSampling

/-- Remove entire genuine marked graph sections while the projection of
the remainder onto the original inputs is large. The count of exceptions
is a count of input contexts and is independent of vertical multiplicity. -/
theorem cover_projected_original_graph {X Y : Type*} (P : Finset (X × Y))
    (model : Finset X → (X → Y) → Prop) {T u : ℕ} (positive : 0 < u)
    (extract : ∀ R ⊆ P, T ≤ (R.image Prod.fst).card →
      ∃ (D : Finset X) (f : X → Y), u ≤ D.card ∧ model D f ∧ ∀ x ∈ D, (x,f x) ∈ R) :
    ∃ (models : List (Finset X × (X → Y))) (R : Finset (X × Y)), R ⊆ P ∧
      (R.image Prod.fst).card<T ∧ models.length*u ≤ P.card ∧
      (∀ s ∈ models, u ≤ s.1.card ∧ model s.1 s.2 ∧ ∀ x ∈ s.1, (x,s.2 x) ∈ P) ∧
      ∀ x ∈ P, x ∈ R ∨ ∃ s ∈ models, x.1 ∈ s.1 ∧ x.2=s.2 x.1 := by
  classical
  have loop (k : ℕ) : ∀ U : Finset (X × Y), U ⊆ P → U.card=k →
      ∃ (M : List (Finset X × (X → Y))) (R : Finset (X × Y)), R ⊆ U ∧
        (R.image Prod.fst).card<T ∧ M.length*u ≤ U.card ∧
        (∀ s ∈ M, u ≤ s.1.card ∧ model s.1 s.2 ∧ ∀ x ∈ s.1, (x,s.2 x) ∈ U) ∧
        ∀ x ∈ U, x ∈ R ∨ ∃ s ∈ M, x.1 ∈ s.1 ∧ x.2=s.2 x.1 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro U sub size
      by_cases small : (U.image Prod.fst).card<T
      · exact ⟨[],U,Subset.rfl,small,by simp,by simp,fun x hx => Or.inl hx⟩
      obtain ⟨D,f,mass,law,genuine⟩ := extract U sub (le_of_not_gt small)
      let C := D.image (fun x => (x,f x))
      have contained : C ⊆ U := by
        intro y hy
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        exact genuine x hx
      have csize : C.card=D.card := card_image_of_injective _ (fun x y eq => congrArg Prod.fst eq)
      have split := card_sdiff_add_card_eq_card contained
      have lt : (U\C).card<k := by omega
      obtain ⟨M,R,remain,error,len,old,all⟩ := ih (U\C).card lt (U\C) (sdiff_subset.trans sub) rfl
      refine ⟨(D,f)::M,R,remain.trans sdiff_subset,error,?_,?_,?_⟩
      · rw [List.length_cons,Nat.succ_mul]
        omega
      · intro s hs
        rcases List.mem_cons.mp hs with rfl|hs
        · exact ⟨mass,law,genuine⟩
        · obtain ⟨a,b,c⟩ := old s hs
          exact ⟨a,b,fun x hx => sdiff_subset (c x hx)⟩
      · intro y hy
        by_cases chosen : y ∈ C
        · obtain ⟨x,hx,rfl⟩ := mem_image.mp chosen
          exact Or.inr ⟨(D,f),List.mem_cons_self,hx,rfl⟩
        · rcases all y (mem_sdiff.mpr ⟨hy,chosen⟩) with hr|⟨s,hs,yes,eq⟩
          · exact Or.inl hr
          · exact Or.inr ⟨s,List.mem_cons_of_mem _ hs,yes,eq⟩
  exact loop P.card P Subset.rfl rfl


theorem cover_original_graph_by_prescribed_selectors {X Y : Type*} [Nonempty Y] (P : Finset (X × Y))
    (model : Finset X → (X → Y) → Prop) {T u : ℕ} (up : 0<u)
    (restrict : ∀ (S : Finset X) (f : X → Y), T ≤ S.card → (∀ x ∈ S, (x,f x) ∈ P) →
      ∃ D ⊆ S, u ≤ D.card ∧ model D f) :
    ∃ (M : List (Finset X × (X → Y))) (R : Finset (X × Y)), R ⊆ P ∧
      (R.image Prod.fst).card<T ∧ M.length*u ≤ P.card ∧
      (∀ s ∈ M, u ≤ s.1.card ∧ model s.1 s.2 ∧ ∀ x ∈ s.1, (x,s.2 x) ∈ P) ∧
      ∀ x ∈ P, x ∈ R ∨ ∃ s ∈ M, x.1 ∈ s.1 ∧ x.2=s.2 x.1 := by
  classical
  apply cover_projected_original_graph P model up
  intro R sub size
  let S := R.image Prod.fst
  have has (x : X) (hx : x ∈ S) : ∃ y, (x,y) ∈ R := by
    obtain ⟨⟨v,y⟩,hh,e⟩ := mem_image.mp hx
    change v=x at e
    exact ⟨y,e ▸ hh⟩
  let f (x : X) := if h : x ∈ S then (has x h).choose else Classical.choice inferInstance
  have hit (x : X) (hx : x ∈ S) : (x,f x) ∈ R := by
    simpa only [f,dif_pos hx] using (has x hx).choose_spec
  obtain ⟨D,inside,mass,law⟩ := restrict S f size (fun x hx => sub (hit x hx))
  exact ⟨D,f,mass,law,fun x hx => hit x (inside hx)⟩

end E138Regularity.PhysicalProbeSampling
