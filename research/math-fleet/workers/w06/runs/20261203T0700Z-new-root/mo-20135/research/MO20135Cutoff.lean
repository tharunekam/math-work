import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

open Filter

namespace OMA.S_mo_20135

/-- For each density, the inverse of the scale m log m eventually lies below n / D. -/
theorem eventually_cutoff_small (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m : ℝ) * Real.log m < n → D * m ≤ n := by
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.exp (D : ℝ))
  refine eventually_atTop.2 ⟨D * M, ?_⟩
  intro n hn m hm
  by_cases h : m ≤ M
  · exact (Nat.mul_le_mul_left D h).trans hn
  · have hMm : (M : ℝ) < m := by exact_mod_cast Nat.lt_of_not_ge h
    have hexp : Real.exp (D : ℝ) ≤ m := (hM.trans hMm).le
    have hpos : 0 < (m : ℝ) := (Real.exp_pos _).trans_le hexp
    have hlog : (D : ℝ) ≤ Real.log m := (Real.le_log_iff_exp_le hpos).2 hexp
    have hDn : (D : ℝ) * m < n := calc
      (D : ℝ) * m = m * D := mul_comm _ _
      _ ≤ m * Real.log m := mul_le_mul_of_nonneg_left hlog hpos.le
      _ < n := hm
    exact_mod_cast hDn.le

end OMA.S_mo_20135
