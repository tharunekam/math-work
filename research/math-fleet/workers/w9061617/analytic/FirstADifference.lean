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
  exact É.𝓠 f h n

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

/-- Effective van der Corput estimate for the shifted logarithm. It uses only
the derivative of the original log phase and the finite second-derivative test. -/
theorem log_correlation_bound {P a b h : ℕ} (hP : 1 ≤ P) (ha : P ≤ a)
    (hab : a+1 ≤ b) (hb : b+h ≤ 2*P) (hh : 0 < h) {T : ℝ} (hT : 0 < T) :
    ‖∑ n ∈ Icc a b, É.æ (É.Ý T (n+h) - É.Ý T n)‖ ≤
      (2*(h:ℝ)*T/(P:ℝ)^2+2) *
      (6+4/Real.sqrt ((h:ℝ)*T/(4*(P:ℝ)^3))) := by
  let g := fun k : ℕ ↦ É.Ý T (k+h) - É.Ý T k
  have hPpos : 0 < (P:ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hhr : 0 < (h:ℝ) := by exact_mod_cast hh
  have bounds (n : ℕ) (hn : a ≤ n) (hend : n+2 ≤ b) :=
    log_correlation_curvature hP (ha.trans hn) (show n+h+2 ≤ 2*P by omega) hT.le
  have lower (n : ℕ) (hn : a ≤ n) (hend : n+2 ≤ b) :
      (h:ℝ)*T/(4*(P:ℝ)^3) ≤ É.Ă g (n+1) - É.Ă g n := by
    simpa only [g, É.Ὦ, mul_div_assoc] using (bounds n hn hend).1
  have upper : É.Ă g (b-1) - É.Ă g a ≤ 2*(h:ℝ)*T/(P:ℝ)^2 := by
    have ht := É.auo (É.Ă g) (A:=a) (c:=(h:ℝ)*(2*T/(P:ℝ)^3)) (b-1-a) (by
      intro n hn hn'
      exact (bounds n hn (by omega)).2)
    rw [show a+(b-1-a)=b-1 by omega] at ht
    have len : ((b-1-a:ℕ):ℝ) ≤ P := by exact_mod_cast (show b-1-a ≤ P by omega)
    calc
      _ ≤ ((b-1-a:ℕ):ℝ)*((h:ℝ)*(2*T/(P:ℝ)^3)) := ht
      _ ≤ (P:ℝ)*((h:ℝ)*(2*T/(P:ℝ)^3)) := mul_le_mul_of_nonneg_right len (by positivity)
      _ = _ := by field_simp [hPpos.ne'] <;> ring
  exact (É.afg g hab (by positivity) lower).trans
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

#print axioms log_correlation_bound

#print axioms log_correlation_curvature
end Fleet687.ClassicalPairs
