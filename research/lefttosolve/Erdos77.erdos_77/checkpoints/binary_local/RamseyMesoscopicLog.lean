import RamseyMesoscopic
import RamseyDrift
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Erdos77Mesoscopic

open Filter SimpleGraph Erdos77Bounds Erdos77RamseyDrift

/-- The increasing part of the actual unnormalized Ramsey logarithm,
measured per vertex of the smaller index. Each positive integer tilt
gives one bound valid for all n and d. -/
theorem log_growth_per_index (n d t : ℕ) (tp : 0<t) :
    (Real.log (diagonalRamsey (n+1+d):ℝ) - Real.log (diagonalRamsey (n+1):ℝ)) /
      ((n:ℝ)+1) ≤ 1/(t:ℝ) + (d:ℝ)/((n:ℝ)+1)*(Real.log 4 + Real.log ((t:ℝ)+1)) := by
  have x : (0:ℝ)<(n:ℝ)+1 := by positivity
  have tpos : (0:ℝ)<t := by exact_mod_cast tp
  have t1 : (0:ℝ)<(t:ℝ)+1 := by positivity
  have rpos (s : ℕ) (sp : 0<s) : (0:ℝ)<diagonalRamsey s := by
    exact_mod_cast sp.trans_le (le_diagonalRamsey s)
  have small := rpos (n+1) (by omega)
  have large := rpos (n+1+d) (by omega)
  have z : (diagonalRamsey (n+1+d):ℝ)*(t:ℝ)^n ≤
      4^d*((t:ℝ)+1)^(n+d)*(diagonalRamsey (n+1):ℝ) := by
    exact_mod_cast diagonal_tilted_modulus n d t
  have lg := Real.log_le_log (mul_pos large (pow_pos tpos n)) z
  rw [Real.log_mul large.ne' (pow_ne_zero _ tpos.ne'),
    Real.log_mul (mul_ne_zero (pow_ne_zero _ (by norm_num : (4:ℝ)≠0)) (pow_ne_zero _ t1.ne')) small.ne',
    Real.log_mul (pow_ne_zero _ (by norm_num : (4:ℝ)≠0)) (pow_ne_zero _ t1.ne'),
    Real.log_pow, Real.log_pow, Real.log_pow, Nat.cast_add] at lg
  have tilt : Real.log ((t:ℝ)+1)-Real.log (t:ℝ) ≤ 1/(t:ℝ) := calc
    _ = Real.log (((t:ℝ)+1)/(t:ℝ)) := (Real.log_div t1.ne' tpos.ne').symm
    _ ≤ ((t:ℝ)+1)/(t:ℝ)-1 := Real.log_le_sub_one_of_pos (div_pos t1 tpos)
    _ = _ := by field_simp; ring
  have weighted := mul_le_mul_of_nonneg_left tilt (Nat.cast_nonneg n)
  apply (div_le_iff₀ x).2
  have expand : (1/(t:ℝ) + (d:ℝ)/((n:ℝ)+1)*(Real.log 4+Real.log ((t:ℝ)+1))) * ((n:ℝ)+1) =
    (n:ℝ)*(1/(t:ℝ)) + 1/(t:ℝ) + (d:ℝ)*(Real.log 4+Real.log ((t:ℝ)+1)) := by
    field_simp
    ring
  rw [expand]
  nlinarith only [lg, weighted, one_div_nonneg.mpr tpos.le]

/-- A perturbation by d=o(n+1) cannot change the exponential growth
rate of the actual Ramsey numbers, even along a sequence of base indices
where the normalized logarithms themselves have different limit points. -/
theorem sublinear_log_growth (n d : ℕ → ℕ)
    (hd : Tendsto (fun i => (d i:ℝ)/((n i:ℝ)+1)) atTop (𝓝 0)) :
    Tendsto (fun i => (Real.log (diagonalRamsey (n i+1+d i):ℝ) -
      Real.log (diagonalRamsey (n i+1):ℝ)) / ((n i:ℝ)+1)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε eps
  obtain ⟨t, ht⟩ := exists_nat_gt (2/ε)
  have tp : (0:ℝ)<t := (by positivity : (0:ℝ)<2/ε).trans ht
  have tnat : 0<t := by exact_mod_cast tp
  have coeff : 1/(t:ℝ)<ε/2 := by
    apply (div_lt_iff₀ tp).2
    have b := (div_lt_iff₀ eps).1 ht
    nlinarith only [b]
  let K := Real.log 4 + Real.log ((t:ℝ)+1)
  have terr : Tendsto (fun i => (d i:ℝ)/((n i:ℝ)+1)*K) atTop (𝓝 0) := by
    simpa only [zero_mul] using hd.mul_const K
  have tiny := (tendsto_order.1 terr).2 (ε/2) (half_pos eps)
  filter_upwards [tiny] with i hi
  have pos : (0:ℝ)<diagonalRamsey (n i+1) := by
    exact_mod_cast (show 0<n i+1 by omega).trans_le (le_diagonalRamsey (n i+1))
  have mono : (diagonalRamsey (n i+1):ℝ) ≤ diagonalRamsey (n i+1+d i) := by
    exact_mod_cast diagonalRamsey_monotone (by omega : n i+1≤n i+1+d i)
  have nonneg := div_nonneg (sub_nonneg.mpr (Real.log_le_log pos mono))
    (show (0:ℝ)≤(n i:ℝ)+1 by positivity)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg nonneg]
  have upper := log_growth_per_index (n i) (d i) t tnat
  change _ < ε/2 at hi
  dsimp only [K] at hi
  linarith only [upper, coeff, hi]

/-- Sublinear changes of index preserve the normalized logarithm of the
actual diagonal Ramsey number, with no convergence assumption at the base indices. -/
theorem nearby_normalizedLog (n d : ℕ → ℕ)
    (hd : Tendsto (fun i => (d i:ℝ)/((n i:ℝ)+1)) atTop (𝓝 0)) :
    Tendsto (fun i => normalizedLog (n i+1+d i)-normalizedLog (n i+1)) atTop (𝓝 0) := by
  have small : Tendsto (fun i => normalizedLog (n i+1+d i) * ((d i:ℝ)/((n i:ℝ)+1))) atTop (𝓝 0) := by
    apply squeeze_zero (fun i => mul_nonneg (normalizedLog_nonneg _) (by positivity))
      (fun i => mul_le_mul_of_nonneg_right (normalizedLog_le_log_four _) (by positivity))
    simpa only [mul_zero] using hd.const_mul (Real.log 4)
  have combined := (sublinear_log_growth n d hd).sub small
  rw [sub_zero] at combined
  apply (tendsto_congr' ?_).1 combined
  filter_upwards [] with i
  have x : (n i:ℝ)+1 ≠ 0 := by positivity
  have y : (n i:ℝ)+1+(d i:ℝ) ≠ 0 := by positivity
  simp only [normalizedLog, Nat.cast_add, Nat.cast_one]
  field_simp [x, y]
  ring

end Erdos77Mesoscopic

#print axioms Erdos77Mesoscopic.log_growth_per_index
#print axioms Erdos77Mesoscopic.sublinear_log_growth
#print axioms Erdos77Mesoscopic.nearby_normalizedLog
