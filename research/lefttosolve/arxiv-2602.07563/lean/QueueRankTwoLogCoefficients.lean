import QueuePhysicalMomentJet

noncomputable section

namespace WastlundRankTwoLogCoefficients

open WastlundQueueHoldingProducts WastlundQueuePhysicalProducts WastlundQueuePhysicalMomentJet

/-- Exact normalized physical transform on the two-by-two board. -/
theorem physical_two (x : ℝ) (hx : |x| < 1) :
    physical 2 2 2 (x : ℂ) = (((1 - x/2) / (1 - x)^3 : ℝ) : ℂ) := by
  have hx1 : x < 1 := lt_of_le_of_lt (le_abs_self x) hx
  have hne : (1:ℂ) - (x:ℂ) ≠ 0 := by
    exact_mod_cast (sub_ne_zero.mpr (ne_of_gt hx1))
  have hz : ‖argument 2 2 2 (x:ℂ)‖ < ((2:ℝ)*2)/2 := by
    norm_num [argument,norm_mul,Complex.norm_real,Real.norm_eq_abs] <;> linarith
  rw [physical,integral_eq_products (by decide : 2 ≤ 2) (by decide : 2 ≤ 2)
    (by decide : 2 ≤ 2) _ hz]
  norm_num [terminal,collect,stagePaths,row,down,push,base,mark,rowScale,eval,product,holding]
  <;> push_cast
  <;> field_simp [hne]
  <;> ring

/-- Coefficient of degree n+1 of the normalized physical log transform. -/
def coeff (n : ℕ) : ℝ := (3 - (1/2 : ℝ)^(n+1)) / ((n:ℝ)+1)

theorem log_physical_series (x : ℝ) (hx : |x| < 1) :
    HasSum (fun n : ℕ => coeff n * x^(n+1))
      (Real.log (physical 2 2 2 (x:ℂ)).re) := by
  have h1 : 0 < 1-x := by linarith [le_abs_self x]
  have h2 : 0 < 1-x/2 := by linarith
  have hhalf : |x/2|<1 := by rw [abs_div]; norm_num; linarith
  have A := (Real.hasSum_pow_div_log_of_abs_lt_one hx).mul_left 3
  have B := Real.hasSum_pow_div_log_of_abs_lt_one hhalf
  have H := A.sub B
  rw [physical_two x hx,Complex.ofReal_re,Real.log_div h2.ne' (pow_ne_zero _ h1.ne'),
    Real.log_pow]
  have hterms : (fun n : ℕ => coeff n * x^(n+1)) =
      (fun n : ℕ => (3 : ℝ) * (x^(n+1)/((n:ℝ)+1)) -
        (x/2)^(n+1)/((n:ℝ)+1)) := by
    funext n
    simp only [coeff, div_eq_mul_inv, one_mul, mul_pow]
    ring
  have hlogs : Real.log (1-x/2) - ((3 : ℕ) : ℝ) * Real.log (1-x) =
      (3 : ℝ) * -Real.log (1-x) - -Real.log (1-x/2) := by
    norm_num <;> ring
  rw [hterms, hlogs]
  exact H

/-- The middle coefficient of degrees one to three violates log-concavity. -/
theorem physical_log_not_concave :
    coeff 1 ^ 2 < coeff 0 * coeff 2 := by norm_num [coeff]

end WastlundRankTwoLogCoefficients
