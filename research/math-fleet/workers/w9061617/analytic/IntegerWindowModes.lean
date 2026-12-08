import Mathlib

namespace Fleet687.ClassicalPairs
open Finset

theorem integer_trapezoid (w : ℕ → ℂ) {a b : ℕ} (ab : a ≤ b) :
    (∑ n ∈ Icc a b, w n) =
      ((∑ n ∈ Ico a b, w n)/2+(∑ n ∈ Ico a b, w (n+1))/2)+(w a+w b)/2 := by
  obtain ⟨L,rfl⟩ : ∃ L, b=a+L := ⟨b-a,by omega⟩
  have shift (g : ℕ → ℂ) (n:ℕ) :
      (∑ k∈Ico a (a+n),g k)=∑ j∈range n,g (a+j) := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp
  rw [← Finset.Ico_add_one_right_eq_Icc, Nat.add_assoc,shift,shift,shift]
  have left := Finset.sum_range_succ (fun n ↦ w (a+n)) L
  have right := Finset.sum_range_succ' (fun n ↦ w (a+n)) L
  simp only [Nat.add_zero,←Nat.add_assoc] at right
  linear_combination (1/2:ℂ)*left + (1/2:ℂ)*right

/-- Only modes 0 and 1 require separate estimates when the physical
logarithmic slope is between zero and one. -/
theorem seventeen_modes (J : ℤ → ℂ) {B₀ B₁ : ℝ}
    (zero : ‖J 0‖ ≤ B₀) (one : ‖J 1‖ ≤ B₁)
    (other : ∀ k:ℤ, k ≤ -1 ∨ 2 ≤ k → ‖J k‖ ≤ 4) :
    ‖J 0+∑ n ∈ range 8, (J ((n:ℤ)+1)+J (-((n:ℤ)+1)))‖ ≤ B₀+B₁+60 := by
  let f := fun n:ℕ ↦ J ((n:ℤ)+1)+J (-((n:ℤ)+1))
  have tail : ‖∑ n∈range 7, f (n+1)‖ ≤ 56 := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _n ∈ range 7, (8:ℝ) := by
        apply sum_le_sum
        intro n _
        exact (norm_add_le _ _).trans (by
          have pos := other (((n+1:ℕ):ℤ)+1) (Or.inr (by omega))
          have neg := other (-(((n+1:ℕ):ℤ)+1)) (Or.inl (by omega))
          linarith)
      _ = _ := by norm_num
  have first : ‖f 0‖ ≤ B₁+4 := by
    simpa only [f,Nat.cast_zero,zero_add] using
      (norm_add_le (J 1) (J (-1))).trans (add_le_add one (other (-1) (Or.inl le_rfl)))
  change ‖J 0+∑ n ∈ range (7+1), f n‖ ≤ _
  rw [Finset.sum_range_succ']
  have inner := (norm_add_le (∑ n∈range 7, f (n+1)) (f 0)).trans (add_le_add tail first)
  exact (norm_add_le _ _).trans (by linarith [add_le_add zero inner])

#print axioms integer_trapezoid
#print axioms seventeen_modes
end Fleet687.ClassicalPairs
