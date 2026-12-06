import PlaneRound

namespace OrdinalRay

open SimpleGraph

universe u

private theorem finset_appears {V : Type u} (K : ℕ → Finset V)
    (increasing : Monotone K) (F : Finset V) (each : ∀ x ∈ F, ∃ n, x ∈ K n) :
    ∃ n, ∀ x ∈ F, x ∈ K n := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x F _ ih =>
    obtain ⟨a,ha⟩ := each x (Finset.mem_insert_self _ _)
    obtain ⟨b,hb⟩ := ih (fun y hy => each y (Finset.mem_insert_of_mem hy))
    refine ⟨max a b, ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | old
    · exact increasing (le_max_left _ _) ha
    · exact increasing (le_max_right _ _) (hb y old)

/-- In a rayless graph on infinitely many countable columns, one independent
set has infinitely many vertices in each of infinitely many columns. -/
theorem independent_in_infinitely_many_columns {J : Type u} [Infinite J]
    (G : SimpleGraph (J × ℕ)) (hr : ¬ HasRay G) :
    ∃ S : Set (J × ℕ), G.IsIndepSet S ∧ (liveColumns S).Infinite := by
  classical
  let start : PlaneState G :=
    { chosen := ∅
      active := ∅
      rest := Set.univ
      ind := by simp
      safe := by simp
      many := by
        apply (Set.infinite_univ : (Set.univ : Set J).Infinite).mono
        intro j _
        exact (Set.infinite_univ : (Set.univ : Set ℕ).Infinite)
      live := by simp }
  let seq : ℕ → PlaneState G := Nat.rec start (fun _ s => (plane_round G hr s).choose)
  have spec (n : ℕ) : (seq n).active ⊆ (seq (n+1)).active ∧
      (seq n).chosen ⊆ (seq (n+1)).chosen ∧
      (∃ i ∈ (seq (n+1)).active, i ∉ (seq n).active) ∧
      ∀ i ∈ (seq n).active, ∃ x ∈ (seq (n+1)).chosen, x ∉ (seq n).chosen ∧ x.1 = i :=
    (plane_round G hr (seq n)).choose_spec
  have nesting : Monotone (fun n => (seq n).chosen) :=
    monotone_nat_of_le_succ (fun n => (spec n).2.1)
  have labels : Monotone (fun n => (seq n).active) :=
    monotone_nat_of_le_succ (fun n => (spec n).1)
  let S : Set (J × ℕ) := {x | ∃ n, x ∈ (seq n).chosen}
  let used : Set J := {j | ∃ n, j ∈ (seq n).active}
  have many : used.Infinite := by
    intro hf
    obtain ⟨b,bound⟩ := finset_appears _ labels hf.toFinset
      (fun i hi => hf.mem_toFinset.mp hi)
    obtain ⟨i,later,earlier⟩ := (spec b).2.2.1
    exact earlier (bound i (hf.mem_toFinset.mpr ⟨b+1,later⟩))
  refine ⟨S, (isIndepSet_iff G).2 ?_, many.mono ?_⟩
  · rintro x ⟨n,hn⟩ y ⟨m,hm⟩ ne adj
    exact (seq (max n m)).ind (nesting (le_max_left _ _) hn)
      (nesting (le_max_right _ _) hm) ne adj
  · rintro j ⟨a,active⟩
    apply (infinite_columnPart_iff S j).1
    intro hf
    obtain ⟨b,bound⟩ := finset_appears _ nesting hf.toFinset
      (fun x hx => (hf.mem_toFinset.mp hx).1)
    let n := max a b
    have aj : j ∈ (seq n).active := labels (le_max_left _ _) active
    obtain ⟨x, picked, fresh, col⟩ := (spec n).2.2.2 j aj
    have mem : x ∈ columnPart S j := ⟨⟨n+1,picked⟩,col⟩
    exact fresh (nesting (le_max_right _ _) (bound x (hf.mem_toFinset.mpr mem)))

end OrdinalRay

#print axioms OrdinalRay.independent_in_infinitely_many_columns
