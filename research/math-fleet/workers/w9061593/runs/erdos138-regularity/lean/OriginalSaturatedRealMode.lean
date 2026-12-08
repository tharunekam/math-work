import OriginalCommonPathFourierDeficit

open Finset
open scoped BigOperators

namespace E138Regularity.OriginalFourierDeficit

def originalRealPhase (s : Bool) : ℂ := if s then 1 else -1

private theorem real_phase_sq (s : Bool) : (originalRealPhase s)^2 = 1 := by
  cases s <;> norm_num [originalRealPhase]

/-- Equality of squared character values at two original sites forces the trivial character in
odd prime characteristic. This includes equality of directions up to opposite real signs. -/
theorem trivial_mode_of_two_squared_values {p : ℕ} [Fact p.Prime]
    (two : (2 : ZMod p) ≠ 0) (χ : AddChar (ZMod p) ℂ) {u v : ZMod p}
    (different : v ≠ u) (same : (χ u)^2=(χ v)^2) : χ = 1 := by
  have distinct : 2 • v ≠ 2 • u := by
    simpa only [two_nsmul, ← two_mul] using
      (fun eq => different (mul_left_cancel₀ two eq) : (2 : ZMod p)*v ≠ 2*u)
  have values : χ (2 • u) = χ (2 • v) := by
    simpa only [AddChar.map_nsmul_eq_pow] using same
  apply same_mode_from_two_origins χ 1 distinct (c := 1) (d := χ (2 • u)) one_ne_zero
  · simp
  · simpa only [one_mul, AddChar.one_apply, mul_one] using values.symm

/-- Vanishing weighted empirical phase error forces the zero frequency in a genuinely real
row once two original sites have positive weight. No uniform lower mass is assumed. -/
theorem trivial_mode_of_saturated_real_row {p : ℕ} [Fact p.Prime] (two : (2 : ZMod p) ≠ 0)
    (χ : AddChar (ZMod p) ℂ) (w : ZMod p → ℝ) (positive : ∀ x, 0 ≤ w x)
    (sign : ZMod p → Bool) (phase : ℂ) (unit : phase ≠ 0) {u v : ZMod p}
    (different : v ≠ u) (wu : 0 < w u) (wv : 0 < w v)
    (exactFit : ∑ x, w x * Complex.normSq (originalRealPhase (sign x)-phase*χ x) = 0) : χ = 1 := by
  have terms := (Finset.sum_eq_zero_iff_of_nonneg
    (fun x (_ : x ∈ (Finset.univ : Finset (ZMod p))) =>
      mul_nonneg (positive x) (Complex.normSq_nonneg _))).mp exactFit
  have square (x : ZMod p) (occupied : 0 < w x) : phase^2 * (χ x)^2 = 1 := by
    have z := (mul_eq_zero.mp (terms x (Finset.mem_univ x))).resolve_left occupied.ne'
    have fit := sub_eq_zero.mp (Complex.normSq_eq_zero.mp z)
    rw [← mul_pow, ← fit, real_phase_sq]
  apply trivial_mode_of_two_squared_values two χ different
  exact mul_left_cancel₀ (pow_ne_zero 2 unit) ((square u wu).trans (square v wv).symm)

end E138Regularity.OriginalFourierDeficit
