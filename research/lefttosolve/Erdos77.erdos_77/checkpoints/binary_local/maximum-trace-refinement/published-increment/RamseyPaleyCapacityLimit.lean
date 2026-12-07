import RamseyPaleyCapacityMaximum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace Erdos77PaleyCapacity

open Filter
open scoped Topology

private theorem root_of_power (c : ℝ) (hc : 0 ≤ c) {s : ℕ} (hs : 0 < s) :
    (c^s)^(1/(s:ℝ)) = c := by
  have sn : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc, one_div, mul_inv_cancel₀ sn, Real.rpow_one]

/-- The root of the actual finite Paley block capacity converges. This
optimization imposes the ten witness-block constraints in each coordinate. -/
theorem capacity_root_tendsto :
    Tendsto (fun s : ℕ => (capacity s : ℝ)^(1/(s:ℝ))) atTop (𝓝 ((9:ℝ)/2)) := by
  let a : ℝ := 9/2
  have ap : 0 < a := by norm_num [a]
  apply tendsto_order.mpr
  constructor
  · intro c hc
    filter_upwards [eventually_ge_atTop 128] with s large
    have ps : 0 < s := by omega
    have base : a^s ≤ (capacity s:ℝ) := by
      change ((9:ℝ)/2)^s ≤ _
      rw [div_pow]
      apply (div_le_iff₀ (by positivity)).mpr
      have hu := pure_exponential_le_capacity large
      rw [Nat.mul_comm] at hu
      exact_mod_cast hu
    have comp := Real.rpow_le_rpow (pow_nonneg ap.le s) base (by positivity : (0:ℝ)≤1/(s:ℝ))
    rw [root_of_power a ap.le ps] at comp
    exact hc.trans_le comp
  · intro c hc
    have cp : 0 < c := ap.trans hc
    have ratio : a/c < 1 := (div_lt_one cp).mpr hc
    have ev : ∀ᶠ s : ℕ in atTop, (s:ℝ)*(a/c)^s < 1 := by
      simpa only [pow_one] using
        (tendsto_pow_const_mul_const_pow_of_lt_one 1 (div_nonneg ap.le cp.le) ratio).eventually
          (eventually_lt_nhds (show (0:ℝ)<1 by norm_num))
    filter_upwards [ev,eventually_ge_atTop 1] with s small ps
    have base : (capacity s:ℝ) ≤ (s:ℝ)*a^s := by
      change (capacity s:ℝ) ≤ (s:ℝ)*((9:ℝ)/2)^s
      rw [div_pow, ← mul_div_assoc]
      apply (le_div_iff₀ (by positivity)).mpr
      have hu := (capacity_numerical ps).2
      rw [Nat.mul_comm (2^s), Nat.mul_comm (9^s)] at hu
      exact_mod_cast hu
    have small' : (s:ℝ)*a^s < c^s := by
      rw [div_pow, ← mul_div_assoc] at small
      simpa only [one_mul] using (div_lt_iff₀ (pow_pos cp s)).mp small
    have root := Real.rpow_lt_rpow (Nat.cast_nonneg _) (base.trans_lt small')
      (by positivity : (0:ℝ)<1/(s:ℝ))
    rw [root_of_power c cp.le ps] at root
    exact root

end Erdos77PaleyCapacity

#print axioms Erdos77PaleyCapacity.capacity_root_tendsto
