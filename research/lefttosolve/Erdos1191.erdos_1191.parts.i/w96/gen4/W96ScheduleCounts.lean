import W96QuarterCompletion
import W96SparseEdits

/-! Converting a delayed repair schedule into bounds on the actual symmetric difference. -/

namespace W96ScheduleCounts

open W96QuarterCompletion W96ProtectedRecursion W96PermanentLimit W96SparseEdits

/-- At every cutoff frozen from a given stage onward, all final discrepancies
from the original tail occur among marks inserted or deleted by that stage. -/
theorem count_edits_at_freeze {α T} {u : ℕ → State α T} {delay : ℕ → ℕ}
    (mono : Monotone delay)
    (steps : ∀ n, Advance fixed tail State.cutoff (n+1) (u n) (u (n+1)) ∧
      Budget delay (n+1) (u n) (u (n+1))) {k x : ℕ} (freeze : x ≤ delay (k+1)) :
    let A := survivors (fun n => fixed (u n)) (fun n => tail (u n))
    count (edits A T) x ≤ (u k).H.card+(u k).R.card := by
  let A := survivors (fun n => fixed (u n)) (fun n => tail (u n))
  have inc : Monotone (fun n => fixed (u n)) := monotone_nat_of_le_succ (fun n => (steps n).1.fixed)
  have dec : Antitone (fun n => tail (u n)) := antitone_nat_of_succ_le (fun n => (steps n).1.tail)
  have eq_at (z : ℕ) (hz : z ≤ x) : z ∈ A ↔ z ∈ fixed (u k) ∪ tail (u k) := by
    have stable (d : ℕ) :
        z ∈ fixed (u k) ∪ tail (u k) ↔ z ∈ fixed (u (k+d)) ∪ tail (u (k+d)) := by
      induction d with
      | zero => exact Iff.rfl
      | succ d ih => exact ih.trans ((steps (k+d)).2.2.2 z
          ((hz.trans freeze).trans (mono (by omega))))
    have after (j : ℕ) (hj : k ≤ j) :
        z ∈ fixed (u k) ∪ tail (u k) ↔ z ∈ fixed (u j) ∪ tail (u j) := by
      have he : k+(j-k) = j := by omega
      simpa only [he] using stable (j-k)
    change z ∈ survivors _ _ ↔ _
    rw [mem_survivors_iff inc dec]
    constructor
    · rintro ⟨i,hi⟩
      exact (after (max k i) (le_max_left _ _)).mpr (hi _ (le_max_right _ _))
    · intro h
      exact ⟨k,fun j hj => (after j hj).mp h⟩
  let V := (u k).H ∪ (u k).R
  have sub : edits A T ∩ Set.Icc 1 x ⊆ (V : Set ℕ) := by
    rintro z ⟨hz,hw⟩
    rcases hz with ⟨ha,nt⟩ | ⟨ht,na⟩
    · rcases (eq_at z hw.2).mp ha with hf | htail
      · exact Finset.mem_union_left _ hf
      · exact (nt htail.1).elim
    · by_cases hr : z ∈ (u k).R
      · exact Finset.mem_union_right _ hr
      · exact (na ((eq_at z hw.2).mpr (Or.inr ⟨ht,hr⟩))).elim
  have h := Set.ncard_le_ncard sub V.finite_toSet
  rw [Set.ncard_coe_finset] at h
  exact h.trans (Finset.card_union_le _ _)

/-- For any such schedule, the total number of stored marks and deletions
through stage k is bounded by a fixed constant times (k+1)². -/
theorem quadratic_stage_bound {α T} {u : ℕ → State α T} {delay : ℕ → ℕ}
    (budgets : ∀ n, Budget delay (n+1) (u n) (u (n+1))) :
    ∃ C : ℕ, ∀ k, (u k).H.card+(u k).R.card ≤ C*(k+1)^2 := by
  let h := (u 0).H.card
  let d := (u 0).R.card
  have size (k : ℕ) :
      (u k).H.card ≤ h+2*k ∧ (u k).R.card ≤ d+(4*h+3)*k+4*k^2 := by
    induction k with
    | zero => simp [h,d]
    | succ k ih =>
      obtain ⟨old,new,_⟩ := budgets k
      obtain ⟨hs,ds⟩ := ih
      constructor
      · omega
      · nlinarith
  let C := d+5*h+10
  refine ⟨C,fun k => ?_⟩
  obtain ⟨hk,dk⟩ := size k
  have coeff₀ : d+h ≤ C := by dsimp [C]; omega
  have coeff₁ := Nat.mul_le_mul_right k (show 4*h+5 ≤ C by dsimp [C]; omega)
  have coeff₂ := Nat.mul_le_mul_right (k^2) (show 4 ≤ C by dsimp [C]; omega)
  nlinarith [Nat.zero_le (C*k)]

end W96ScheduleCounts
