import Outside33
namespace Erdos142Interval90.Stability

set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem free_of_finite {alternative : Finset ℕ} (in_range : alternative ⊆ Finset.Icc 1 90)
    (certificate : ∀ a : Fin 91, ∀ d : Fin 30, 0 < d.val →
      ¬ (a.val ∈ alternative ∧ a.val+d.val ∈ alternative ∧ a.val+2*d.val ∈ alternative ∧
        a.val+3*d.val ∈ alternative)) : (alternative : Set ℕ).IsAPOfLengthFree 4 := by
  intro T sub isAP
  obtain ⟨a,d,card,terms⟩ := isAP
  have mem (i : ℕ) (hi : i < 4) : a + i*d ∈ T := by
    rw [terms]
    exact ⟨i,by exact_mod_cast hi,by simp⟩
  have positive : 0 < d := by
    by_contra! bad
    have zero : d = 0 := Nat.eq_zero_of_le_zero bad
    have single : T = {a} := by
      apply Set.Subset.antisymm
      · rw [terms,zero]
        rintro _ ⟨i,-,rfl⟩
        simp
      · apply Set.singleton_subset_iff.mpr
        simpa using mem 0 (by decide)
    rw [single] at card
    norm_num at card
  have hit (i : ℕ) (hi : i < 4) : a+i*d ∈ alternative := sub (mem i hi)
  have lo : a ∈ alternative := by simpa using hit 0 (by decide)
  have one : a+d ∈ alternative := by simpa using hit 1 (by decide)
  have last := Finset.mem_Icc.mp (in_range (hit 3 (by decide)))
  have first := Finset.mem_Icc.mp (in_range lo)
  exact (certificate ⟨a,by omega⟩ ⟨d,by omega⟩ positive
    ⟨lo,one,hit 2 (by decide),hit 3 (by decide)⟩).elim


private def outsideExample : Finset ℕ := ([4,7,11,12,13,18,20,21,24,26,29,31,32,33,42,44,47,52,54,55,59,60,61,69,70,71,73,76,80,81,82,84,87] : List ℕ).toFinset

/-- Both ends of the bound use the canonical progression predicate and the
same complement of the standard extremizer. -/
theorem exact_complement :
    (∀ T : Finset ℕ, T ⊆ Finset.Icc 1 90 → (T : Set ℕ).IsAPOfLengthFree 4 →
      (T \ original).card ≤ 33) ∧
    (∃ T : Finset ℕ, T ⊆ complement ∧ (T : Set ℕ).IsAPOfLengthFree 4 ∧ T.card = 33) := by
  refine ⟨outside_le33, outsideExample, by decide +kernel, ?_, by decide +kernel⟩
  exact free_of_finite (by decide +kernel) (by decide +kernel)

end Erdos142Interval90.Stability
