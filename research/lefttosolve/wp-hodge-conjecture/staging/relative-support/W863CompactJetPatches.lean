import W863DetectorOpen

/-! Staged compact-patch jet avoidance. Unlike a full intrinsic singular
locus construction, this only needs a finite compact family of local tests. -/
namespace W863CompactJetPatches

open Set W863DetectorOpen

/-- A continuous family of equations on a compact patch has an open
parameter locus on which the equations have no simultaneous zero. -/
theorem isOpen_no_zero_on_patch {A B E : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace E]
    [T1Space E] [Zero E]
    {K : Set B} (hK : IsCompact K) (F : A × B → E)
    (hF : Continuous F) :
    IsOpen {a : A | ∀ b ∈ K, F (a,b) ≠ 0} := by
  exact isOpen_forall_mem_compact hK (isOpen_ne hF continuous_const)

/-- Finite compact patches can be chosen whenever the images of available
compact patches contain an open cover of the target. The maps need not be
injective or agree on overlaps for this cover-selection lemma. -/
theorem finite_patch_cover {X B ι : Type*} [TopologicalSpace X]
    [TopologicalSpace B] {S : Set X} (hS : IsCompact S)
    (K : ι → Set B) (f : ι → B → X) (O : ι → Set X)
    (hK : ∀ i, IsCompact (K i)) (hO : ∀ i, IsOpen (O i))
    (hsub : ∀ i, S ∩ O i ⊆ f i '' K i)
    (hcover : S ⊆ ⋃ i, O i) :
    ∃ s : Finset ι, (∀ i ∈ s, IsCompact (K i)) ∧
      ∀ x ∈ S, ∃ i ∈ s, ∃ b ∈ K i, f i b = x := by
  classical
  obtain ⟨s, hs⟩ := hS.elim_finite_subcover O hO hcover
  refine ⟨s, fun i _ => hK i, ?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hs hx)
  obtain ⟨his,hix⟩ := mem_iUnion.mp hi
  obtain ⟨b,hb,he⟩ := hsub i ⟨hx,hix⟩
  exact ⟨i,his,b,hb,he⟩

/-- Combining finitely many compact patch tests preserves openness. -/
theorem isOpen_finite_patch_tests {A B E ι : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace E]
    [T1Space E] [Zero E] (s : Finset ι)
    (K : ι → Set B) (F : ι → A × B → E)
    (hK : ∀ i, IsCompact (K i)) (hF : ∀ i, Continuous (F i)) :
    IsOpen {a : A | ∀ i ∈ s, ∀ b ∈ K i, F i (a,b) ≠ 0} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have he : {a : A | ∀ i ∈ (∅ : Finset ι), ∀ b ∈ K i,
          F i (a,b) ≠ 0} = univ := by ext a; simp
      rw [he]
      exact isOpen_univ
  | @insert i s hi ih =>
      have he : {a : A | ∀ j ∈ insert i s, ∀ b ∈ K j,
          F j (a,b) ≠ 0} =
        {a : A | ∀ b ∈ K i, F i (a,b) ≠ 0} ∩
        {a : A | ∀ j ∈ s, ∀ b ∈ K j, F j (a,b) ≠ 0} := by
        ext a
        constructor
        · intro ha
          exact ⟨ha i (Finset.mem_insert_self i s),
            fun j hj => ha j (Finset.mem_insert_of_mem hj)⟩
        · rintro ⟨ha,hs⟩ j hj
          rcases Finset.mem_insert.mp hj with h | h
          · subst j
            exact ha
          · exact hs j h
      rw [he]
      exact (isOpen_no_zero_on_patch (hK i) (F i) (hF i)).inter ih

end W863CompactJetPatches
