import RankFourFormula
import RankFourExtremum

noncomputable section

open Set

namespace WastlundRankFourSquareRoot

open WastlundRankFourFormula WastlundRankFourRecurrence WastlundRankFourExtremum

/-- The square numerator with the same physical variable used in R1. -/
theorem square_eval (r : ℝ) :
    rawNumerator 4 4 (4*(r:ℂ)) = 884736 * (squareSextic r : ℂ) := by
  rw [squareSextic_eq]
  push_cast
  unfold rawNumerator falling jansonRaw g2 g3 g4
  ring

theorem square_denominator (w : ℂ) :
    denominator 4 4 (4*w) = 2359296 * (1-w)^7 * (9-8*w) * (6-4*w)^2 := by
  unfold denominator
  ring

/-- The extremal square numerator zero is an actual zero of the rational
continuation: none of the ten denominator factors vanishes at this point. -/
theorem square_not_pole {r : ℝ} (hr : r ∈ Ioo (43/40 : ℝ) (431/400)) :
    denominator 4 4 (4*(r:ℂ)) ≠ 0 := by
  have h₁ : 1 - (r:ℂ) ≠ 0 := by
    exact_mod_cast (show (1:ℝ)-r ≠ 0 by linarith [hr.1])
  have h₂ : 9 - 8*(r:ℂ) ≠ 0 := by
    exact_mod_cast (show (9:ℝ)-8*r ≠ 0 by linarith [hr.2])
  have h₃ : 6 - 4*(r:ℂ) ≠ 0 := by
    exact_mod_cast (show (6:ℝ)-4*r ≠ 0 by linarith [hr.2])
  rw [square_denominator]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ h₁)) h₂)
    (pow_ne_zero _ h₃)

theorem attained_upper_bound : ∃ r : ℝ, r ∈ Ioo (43/40 : ℝ) (431/400) ∧
    rawNumerator 4 4 (4*(r:ℂ)) = 0 ∧ denominator 4 4 (4*(r:ℂ)) ≠ 0 := by
  obtain ⟨r, ⟨hr,hp,_⟩, _⟩ := existsUnique_simple_zero
  exact ⟨r, hr, by simp [square_eval, hp], square_not_pole hr⟩

end WastlundRankFourSquareRoot
