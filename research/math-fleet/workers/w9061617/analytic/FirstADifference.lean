import CanonicalPhases

/-!
The first A step replaces the logarithmic phase by a shifted difference. The
curvature of that difference is a sum of the original third differences.
This uses the two-sided cubic estimate already present in @carterleffen's checked source.
-/

namespace Fleet687.ClassicalPairs
open Finset

theorem second_difference_shift (f : ℕ → ℝ) (n h : ℕ) :
    É.Ὦ (fun k ↦ f (k+h) - f k) n = ∑ j ∈ range h, É.ἐ f (n+j) := by
  induction h with
  | zero => simp [É.Ὦ, É.Ă]
  | succ h ih =>
    rw [sum_range_succ, ← ih]
    simp only [É.ἐ, É.Ὦ, É.Ă, Nat.succ_eq_add_one, Nat.add_assoc,
      Nat.add_left_comm, Nat.add_comm]
    ring

/-- On a dyadic segment the shifted logarithm has curvature comparable to `h*T/P³`. -/
theorem log_correlation_curvature {P n h : ℕ} (hP : 1 ≤ P) (hn : P ≤ n)
    (hend : n+h+2 ≤ 2*P) {T : ℝ} (hT : 0 ≤ T) :
    (h:ℝ) * (T/(4*(P:ℝ)^3)) ≤ É.Ὦ (fun k ↦ É.Ý T (k+h)-É.Ý T k) n ∧
    É.Ὦ (fun k ↦ É.Ý T (k+h)-É.Ý T k) n ≤ (h:ℝ) * (2*T/(P:ℝ)^3) := by
  rw [second_difference_shift]
  have hPpos : 0 < (P:ℝ) := by exact_mod_cast (show 0 < P by omega)
  have point (j : ℕ) (hj : j ∈ range h) :
      T / (4*(P:ℝ)^3) ≤ É.ἐ (É.Ý T) (n+j) ∧
      É.ἐ (É.Ý T) (n+j) ≤ 2*T/(P:ℝ)^3 := by
    have hjh := mem_range.mp hj
    have low : (P:ℝ) ≤ ((n+j:ℕ):ℝ) := by exact_mod_cast (show P ≤ n+j by omega)
    have high : ((n+j:ℕ):ℝ)+3 ≤ 2*(P:ℝ) := by
      exact_mod_cast (show n+j+3 ≤ 2*P by omega)
    have bounds := É.aw6 hT (show 1 ≤ n+j by omega)
    constructor
    · calc
        _ = 2*T / (2*(P:ℝ))^3 := by field_simp [hPpos.ne'] <;> ring
        _ ≤ 2*T / (((n+j:ℕ):ℝ)+3)^3 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_left₀ (by positivity) high 3)
        _ ≤ _ := bounds.1
    · exact bounds.2.trans (div_le_div_of_nonneg_left (by positivity)
        (pow_pos hPpos 3) (pow_le_pow_left₀ hPpos.le low 3))
  constructor
  · calc
      _ = ∑ _j ∈ range h, T / (4*(P:ℝ)^3) := by simp [nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun j hj ↦ (point j hj).1
  · calc
      _ ≤ ∑ _j ∈ range h, 2*T / (P:ℝ)^3 := sum_le_sum fun j hj ↦ (point j hj).2
      _ = _ := by simp [nsmul_eq_mul]

#print axioms log_correlation_curvature
end Fleet687.ClassicalPairs
