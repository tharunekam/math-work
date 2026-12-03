import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace MO121687.Scalar

/-- The zero atom of the binomial with 2m trials and success probability 1/(m+1). -/
noncomputable def atomZero (m : ℕ) : ℝ := ((m : ℝ) / (m + 1)) ^ (2*m)

theorem atomZero_lower {m : ℕ} (hm : 0 < m) : (324:ℝ)/2401 ≤ atomZero m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hpow : (1 + (m:ℝ)⁻¹) ^ m ≤ (49:ℝ)/18 :=
    Real.one_add_inv_pow_le_exp.trans (Real.exp_one_lt_d9.trans (by norm_num)).le
  have hpos : 0 < (1 + (m:ℝ)⁻¹) ^ m := by positivity
  have hrec := one_div_le_one_div_of_le hpos hpow
  have hid : (m:ℝ) / (m + 1) = (1 + (m:ℝ)⁻¹)⁻¹ := by
    field_simp
  rw [atomZero, Nat.mul_comm 2 m, pow_mul, hid, inv_pow]
  rw [one_div] at hrec
  norm_num at hrec
  nlinarith [sq_nonneg ((1 + (m:ℝ)⁻¹) ^ m)⁻¹,
    mul_nonneg (sub_nonneg.mpr hrec) (show 0 ≤ ((1 + (m:ℝ)⁻¹) ^ m)⁻¹ + 18/49 by positivity)]

theorem hinge_one (w : ℝ) : max (w-1) 0 ≤ (w+1)^2/8 := by
  apply max_le
  · nlinarith [sq_nonneg (w-3)]
  · positivity

theorem hinge_three (w : ℝ) : max (w-3) 0 ≤ (w+1)^2/16 := by
  apply max_le
  · nlinarith [sq_nonneg (w-7)]
  · positivity

/-- Every large size satisfies the three scalar comparisons after the explicit
binomial call formulas and the two quadratic upper bounds have been substituted. -/
theorem three_large_margins {m : ℕ} (hm : 12 ≤ m) :
    let n : ℝ := (m : ℝ) + 1
    let p := atomZero m
    n - 3/2 + n/16 < n - 2 + n*p ∧
    (n-3)/2 + 1/(2:ℝ)^m < 4*n*p-2 ∧
    n/32 < (9*n-n/(n-1))*p-n-2 := by
  dsimp only
  have hm' : (12:ℝ) ≤ m := by exact_mod_cast hm
  have hp := atomZero_lower (m := m) (by omega)
  have hp0 : 0 ≤ atomZero m := by linarith
  have hmul := mul_nonneg (show 0 ≤ (m:ℝ)+1 by positivity)
    (sub_nonneg.mpr hp)
  have hp2 : (2:ℝ)^12 ≤ 2^m := pow_le_pow_right₀ (by norm_num) hm
  have hrec := one_div_le_one_div_of_le (show (0:ℝ) < 2^12 by norm_num) hp2
  norm_num at hrec
  have hrec' : 1/(2:ℝ)^m ≤ 1/4096 := by simpa only [one_div] using hrec
  have hdiv : ((m:ℝ)+1)/((m:ℝ)+1-1) ≤ 2 := by
    apply (div_le_iff₀ (by linarith : 0 < (m:ℝ)+1-1)).2
    linarith
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr hdiv) hp0,
    mul_nonneg (show 0 ≤ 9*((m:ℝ)+1)-2 by linarith) (sub_nonneg.mpr hp)]

#print axioms atomZero_lower
#print axioms hinge_one
#print axioms hinge_three
#print axioms three_large_margins
end MO121687.Scalar
