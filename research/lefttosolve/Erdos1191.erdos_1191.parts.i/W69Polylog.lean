import FormalConjectures.ErdosProblems.«1191»
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Vanishing critical density for polylogarithmic counting functions -/

namespace W69Polylog

open Filter Topology

/-- A polylogarithmic population bound suffices for convergence of the entire
sequence of normalized counts in the registered assertion. -/
theorem critical_tendsto_of_log_bound (A : Set ℕ) (C r : ℝ)
    (hc : ∀ᶠ n : ℕ in atTop,
      ((A ∩ Set.Icc 1 n).ncard : ℝ) ≤ C * (Real.log n) ^ r) :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal
      ((A ∩ Set.Icc 1 n).ncard / (n : ℝ) ^ (1/2 : ℝ) *
        Real.log n ^ (1/2 : ℝ))) atTop (𝓝 0) := by
  have small : Tendsto (fun n : ℕ => (Real.log n) ^ (r + 1/2 : ℝ) /
      (n : ℝ) ^ (1/2 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop (r + 1/2) (by norm_num : 0 < (1/2 : ℝ)))
      |>.tendsto_div_nhds_zero |>.comp tendsto_natCast_atTop_atTop
  have real_limit : Tendsto (fun n : ℕ =>
      ((A ∩ Set.Icc 1 n).ncard : ℝ) / (n : ℝ) ^ (1/2 : ℝ) *
        Real.log n ^ (1/2 : ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ (by simpa using (tendsto_const_nhds (x := C)).mul small)
    · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
      have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      positivity
    · filter_upwards [hc, eventually_ge_atTop (2 : ℕ)] with n h hn
      have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      calc
        _ ≤ C * (Real.log n) ^ r / (n : ℝ) ^ (1/2 : ℝ) * Real.log n ^ (1/2 : ℝ) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h (by positivity))
            (Real.rpow_nonneg hln.le _)
        _ = _ := by
          change _ = C * ((Real.log n) ^ (r + 1/2 : ℝ) / (n : ℝ) ^ (1/2 : ℝ))
          rw [Real.rpow_add hln]
          ring
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp real_limit

end W69Polylog
