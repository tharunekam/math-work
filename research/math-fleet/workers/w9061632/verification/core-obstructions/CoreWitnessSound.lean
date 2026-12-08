module
public import CoreNormalized

public section
namespace E19Obstruction

/-- Each successful branch explicitly colors every row and avoids the vertices
occupied before that branch. -/
theorem sound {k : Nat} (rows : List Nat) (used : Fin k → Nat)
    (found : search rows used = true) :
    ∃ zs : List (Nat × Fin k), zs.map Prod.fst = rows ∧
      zs.Pairwise (fun p q => p.2 = q.2 → p.1 &&& q.1 = 0) ∧
      ∀ p ∈ zs, p.1 &&& used p.2 = 0 := by
  induction rows generalizing used with
  | nil => exact ⟨[], rfl, .nil, by simp⟩
  | cons a rows ih =>
    have choose := List.any_eq_true.mp found
    obtain ⟨c, _, both⟩ := choose
    obtain ⟨free, foundRest⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨zs, corresponding, proper, avoid⟩ := ih _ foundRest
    refine ⟨(a, c) :: zs, by simp [corresponding], List.pairwise_cons.mpr ⟨?_,proper⟩,?_⟩
    · intro pair hp same
      have none := avoid pair hp
      simp only [addLine, if_pos same.symm, Nat.and_or_distrib_left, Nat.or_eq_zero_iff] at none
      exact (Nat.and_comm a pair.1).trans none.2
    · intro pair hp
      rcases List.mem_cons.mp hp with eq | tail
      · cases eq
        exact beq_iff_eq.mp free
      · have none := avoid pair tail
        by_cases same : pair.2 = c
        · simp only [addLine, if_pos same, Nat.and_or_distrib_left, Nat.or_eq_zero_iff] at none
          exact none.1
        · simpa only [addLine, if_neg same] using none

theorem unrestricted_of_normalized {k : Nat} (rows : List Nat) (used : Fin k → Nat)
    (found : normalized rows used = true) : search rows used = true := by
  induction rows generalizing used with
  | nil => rfl
  | cons a rows ih =>
    obtain ⟨c,mem,both⟩ := List.any_eq_true.mp found
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp both
    apply List.any_eq_true.mpr
    exact ⟨c,mem,Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp head).2, ih _ tail⟩⟩

#print axioms sound
#print axioms unrestricted_of_normalized
end E19Obstruction
