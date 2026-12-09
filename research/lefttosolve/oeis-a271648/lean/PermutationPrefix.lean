import PermutationCoding

namespace OeisA271648.Coding

open Scanner

theorem run_append (s : Frame) (t : ℕ) (xs ys : List Letter) :
    run s t (xs++ys) = (run s t xs).bind fun u => run u (t+xs.length) ys := by
  induction xs generalizing s t with
  | nil => simp [run]
  | cons e es ih =>
    cases hh : step s t e with
    | none => simp [run,hh]
    | some v =>
      simpa [run,hh,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih v (t+1)

private def EdgeGrowth (t : ℕ) (s u : Frame) : Prop :=
  (∀ p ∈ s.edges, p ∈ u.edges) ∧
  (∀ p ∈ u.edges, p ∈ s.edges ∨ t ≤ p.1 ∨ t ≤ p.2)

private theorem newEdges_cut {t : ℕ} {r c : Option ℕ} {p : ℕ × ℕ}
    (hp : p ∈ newEdges r c t) : t ≤ p.1 ∨ t ≤ p.2 := by
  cases r <;> cases c <;> simp [newEdges] at hp <;> aesop

private theorem raw_grows {s u : Frame} {t : ℕ} {e : Letter}
    (he : rawStep s t e = some u) : EdgeGrowth t s u := by
  cases e with
  | none =>
    simp [rawStep] at he
    subst u
    constructor
    · intro p hp; exact List.mem_cons_of_mem _ hp
    · intro p hp
      rcases List.mem_cons.mp hp with h | h
      · subst p; exact Or.inr (Or.inl (le_refl _))
      · exact Or.inl h
  | some ij =>
    obtain ⟨i,j⟩ := ij
    cases hr : takeChoice i s.rows with
    | none => simp [rawStep,hr] at he
    | some a =>
      obtain ⟨r,rr⟩ := a
      cases hc : takeChoice j s.cols with
      | none => simp [rawStep,hr,hc] at he
      | some b =>
        obtain ⟨c,cc⟩ := b
        simp [rawStep,hr,hc] at he
        subst u
        constructor
        · intro p hp; exact List.mem_append_right _ hp
        · intro p hp
          rcases List.mem_append.mp hp with h | h
          · exact Or.inr (newEdges_cut h)
          · exact Or.inl h

private theorem step_grows {s u : Frame} {t : ℕ} {e : Letter}
    (he : step s t e = some u) : EdgeGrowth t s u := by
  cases hr : rawStep s t e with
  | none => simp [step,hr] at he
  | some v =>
    by_cases hw : v.rows.length ≤ 4 ∧ v.cols.length ≤ 4
    · simp [step,hr,hw] at he
      subst u
      exact raw_grows hr
    · simp [step,hr,hw] at he

private theorem run_grows {s u : Frame} {t : ℕ} {word : List Letter}
    (he : run s t word = some u) : EdgeGrowth t s u := by
  induction word generalizing s t with
  | nil =>
    simp [run] at he
    subst u
    exact ⟨fun _ h => h,fun _ h => Or.inl h⟩
  | cons e es ih =>
    cases hj : step s t e with
    | none => simp [run,hj] at he
    | some v =>
      simp [run,hj] at he
      have h1 := step_grows hj
      have h2 := ih he
      refine ⟨fun p hp => h2.1 p (h1.1 p hp),?_⟩
      intro p hp
      rcases h2.2 p hp with hold|hrow|hcol
      · exact h1.2 p hold
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (by omega))

theorem prefix_of_encoding {N : ℕ} {π : Equiv.Perm (Fin N)} {xs ys : List Letter}
    (hc : Encodes π (xs++ys)) :
    ∃ s, run empty 0 xs = some s ∧ PrefixOf π xs.length s := by
  obtain ⟨hlen, edges, hclosed, hhost⟩ := hc
  obtain ⟨endRows,_⟩ := complete_projections hclosed
  rw [hlen] at endRows
  have hend : run empty 0 (xs++ys) = some ⟨[],[],edges⟩ := hclosed
  rw [run_append] at hend
  cases hx : run empty 0 xs with
  | none => simp [hx] at hend
  | some s =>
    simp [hx] at hend
    have hv : Valid xs.length s := by simpa using run_valid valid_empty hx
    have later := run_grows hend
    refine ⟨s,by first | exact hx | rfl,hv,?_⟩
    intro r c
    constructor
    · intro hp
      have hr := List.mem_range.mp (hv.1.mem_iff.mp (List.mem_append_right _ <|
        List.mem_map.mpr (show ∃ p ∈ s.edges, Prod.fst p = r from ⟨(r,c),hp,rfl⟩)))
      have hc' := List.mem_range.mp (hv.2.mem_iff.mp (List.mem_append_right _ <|
        List.mem_map.mpr (show ∃ p ∈ s.edges, Prod.snd p = c from ⟨(r,c),hp,rfl⟩)))
      have hg : (r,c) ∈ edges := later.1 _ hp
      have hrN : r < N := List.mem_range.mp (endRows.mem_iff.mp <|
        List.mem_map.mpr ⟨(r,c),hg,rfl⟩)
      let i : Fin N := ⟨r,hrN⟩
      have heq := eq_of_nodup_projection Prod.fst
        (endRows.nodup_iff.mpr List.nodup_range) (hhost i) hg rfl
      exact ⟨hr,hc',i,rfl,congrArg Prod.snd heq⟩
    · rintro ⟨hr,hc',i,rfl,rfl⟩
      rcases later.2 _ (hhost i) with h|h|h
      · exact h
      · exact False.elim ((Nat.not_le_of_lt hr) h)
      · exact False.elim ((Nat.not_le_of_lt hc') h)

end OeisA271648.Coding
