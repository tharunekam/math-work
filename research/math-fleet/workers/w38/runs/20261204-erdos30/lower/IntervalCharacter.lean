import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic

/-! A lower bound for the first Fourier coefficient of a short cyclic interval. -/

namespace W38.IntervalCharacter

variable {M : ℕ} [NeZero M]

/-- The real part of the negative first character is a cosine of the interval coordinate. -/
theorem negative_character_re (j : ℕ) :
    (ZMod.stdAddChar (-(j : ZMod M))).re =
      Real.cos (2 * Real.pi * j / M) := by
  have he : ZMod.stdAddChar (-(j : ZMod M)) =
      Complex.exp (((-(2 * Real.pi * j / M) : ℝ) : ℂ) * Complex.I) := by
    calc
      _ = Complex.exp (2 * Real.pi * Complex.I * (-(j : ℂ)) / M) := by
        simpa using (ZMod.stdAddChar_coe (N := M) (-(j : ℤ)))
      _ = _ := by
        congr 1
        push_cast
        ring
  rw [he, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

/-- Every point within the first sixth of the circle has real part at least one half. -/
theorem half_le_character_re (j : ℕ) (hj : 6*j ≤ M) :
    (1/2 : ℝ) ≤ (ZMod.stdAddChar (-(j : ZMod M))).re := by
  have hm : (0 : ℝ) < M := by exact_mod_cast (NeZero.pos M)
  have hr : (6 : ℝ) * j ≤ M := by exact_mod_cast hj
  have ha : 2 * Real.pi * j / M ≤ Real.pi / 3 := by
    apply (div_le_iff₀ hm).mpr
    nlinarith only [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hr)]
  rw [negative_character_re, ← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) ha

/-- At lengths up to one sixth of the period, the interval coefficient has size at least K/2. -/
theorem short_interval_norm_lower (K : ℕ) (hK : 6*K ≤ M) :
    (K : ℝ)/2 ≤ ‖∑ j ∈ Finset.range K, ZMod.stdAddChar (-(j : ZMod M))‖ := by
  calc
    _ = ∑ _j ∈ Finset.range K, (1/2 : ℝ) := by simp; ring
    _ ≤ ∑ j ∈ Finset.range K, (ZMod.stdAddChar (-(j : ZMod M))).re := by
      apply Finset.sum_le_sum
      intro j hj
      exact half_le_character_re j ((Nat.mul_le_mul_left 6 (Finset.mem_range.mp hj).le).trans hK)
    _ = (∑ j ∈ Finset.range K, ZMod.stdAddChar (-(j : ZMod M))).re :=
      (Complex.re_sum _ _).symm
    _ ≤ _ := Complex.re_le_norm _

end W38.IntervalCharacter
