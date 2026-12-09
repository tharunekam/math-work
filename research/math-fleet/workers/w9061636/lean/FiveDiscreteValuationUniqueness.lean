import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Data.Int.WithZero
import Mathlib.Tactic

open WithZero

namespace BealCM.FiveFibre.ProjectiveCorrespondence

/-- Equivalent discrete valuations with the full integer value group
have the same normalization at every element. -/
theorem surjective_discrete_valuations_eq
    {L : Type*} [Field L] (v w : Valuation L ℤᵐ⁰)
    (surjective_v : Function.Surjective v) (surjective_w : Function.Surjective w)
    (equivalent : v.IsEquiv w) : v = w := by
  obtain ⟨p, value_p⟩ := surjective_v (exp (1 : ℤ))
  obtain ⟨t, value_t⟩ := surjective_w (exp (1 : ℤ))
  have nonzero_vp : v p ≠ 0 := by rw [value_p]; exact exp_ne_zero
  have nonzero_wp : w p ≠ 0 := equivalent.ne_zero.mp nonzero_vp
  have nonzero_wt : w t ≠ 0 := by rw [value_t]; exact exp_ne_zero
  have nonzero_vt : v t ≠ 0 := equivalent.ne_zero.mpr nonzero_wt
  have positive_p : 0 < log (w p) := by
    apply (lt_log_iff_exp_lt nonzero_wp).mpr
    have positive : (1 : ℤᵐ⁰) < v p := by
      rw [value_p, ← exp_zero]
      exact exp_lt_exp.mpr (by norm_num)
    simpa only [exp_zero] using equivalent.one_lt_iff_one_lt.mp positive
  have positive_t : 0 < log (v t) := by
    apply (lt_log_iff_exp_lt nonzero_vt).mpr
    have positive : (1 : ℤᵐ⁰) < w t := by
      rw [value_t, ← exp_zero]
      exact exp_lt_exp.mpr (by norm_num)
    simpa only [exp_zero] using equivalent.one_lt_iff_one_lt.mpr positive
  have power_w : w (t ^ log (w p)) = w p := by
    rw [map_zpow₀, value_t, ← exp_zsmul]
    simpa only [zsmul_eq_mul, mul_one] using exp_log nonzero_wp
  have power_v : v (t ^ log (w p)) = v p := equivalent.eq_iff.mpr power_w
  have product : log (w p) * log (v t) = 1 := by
    have logarithms := congrArg log power_v
    simpa only [map_zpow₀, log_zpow, zsmul_eq_mul, value_p, log_exp] using logarithms
  have lower_p : 1 ≤ log (w p) := by omega
  have lower_t : 1 ≤ log (v t) := by omega
  have upper_p : log (w p) ≤ 1 := by
    have bound := mul_le_mul_of_nonneg_left lower_t positive_p.le
    nlinarith
  have normalized_p : w p = exp (1 : ℤ) := by
    rw [← exp_log nonzero_wp, le_antisymm upper_p lower_p]
  ext x
  by_cases zero : x = 0
  · simp [zero]
  have nonzero_vx : v x ≠ 0 := (Valuation.ne_zero_iff v).mpr zero
  have power : v (p ^ log (v x)) = v x := by
    rw [map_zpow₀, value_p, ← exp_zsmul]
    simpa only [zsmul_eq_mul, mul_one] using exp_log nonzero_vx
  have transported : w (p ^ log (v x)) = w x := equivalent.eq_iff.mp power
  calc
    v x = exp (log (v x)) := (exp_log nonzero_vx).symm
    _ = w (p ^ log (v x)) := by
      rw [map_zpow₀, normalized_p, ← exp_zsmul]
      simp only [zsmul_eq_mul, mul_one]
    _ = w x := transported

#print axioms surjective_discrete_valuations_eq

end BealCM.FiveFibre.ProjectiveCorrespondence
