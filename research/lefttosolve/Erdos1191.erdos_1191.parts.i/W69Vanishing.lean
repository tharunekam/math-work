import W69CubicDensity
import W69Polylog
import Mathlib.Data.Nat.Choose.Bounds

/-! # Convergence of the normalized counting function under a polylogarithmic bound -/

namespace W69Cubic

open Filter Topology

/-- The exact ternary cutoff formula gives a bound for every sufficiently large
integer argument, including the gaps between successive cutoff lengths. -/
theorem critical_tendsto :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal
      ((family ∩ Set.Icc 1 n).ncard / (n : ℝ) ^ (1/2 : ℝ) *
        Real.log n ^ (1/2 : ℝ))) atTop (𝓝 0) := by
  let L := Real.log 3
  have hL : 0 < L := Real.log_pos (by norm_num)
  apply W69Polylog.critical_tendsto_of_log_bound family ((2/L)^3) 3
  filter_upwards [eventually_ge_atTop (27 : ℕ)] with n hn
  let t := Nat.log 3 n
  have ht : 3 ≤ t := Nat.le_log_of_pow_le (by decide) hn
  have hlo : (3 : ℕ)^t ≤ n := Nat.pow_log_le_self _ (by omega)
  have hhi : n < (3 : ℕ)^(t+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hx : n ≤ (3 : ℕ)^(12*t+6)-1 := by
    have h := hhi.trans_le (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : t+1 ≤ 12*t+6))
    omega
  have hncard : (family ∩ Set.Icc 1 n).ncard ≤ (t+3)^3 := by
    calc
      _ ≤ (family ∩ Set.Icc 1 (3^(12*t+6)-1)).ncard :=
        Set.ncard_le_ncard (fun _ h => ⟨h.1, h.2.1, h.2.2.trans hx⟩)
          ((Set.finite_Icc _ _).subset Set.inter_subset_right)
      _ = (t+3).choose 3 := exact_count t
      _ ≤ _ := Nat.choose_le_pow _ _
  have hloR : (3 : ℝ)^t ≤ (n : ℝ) := by exact_mod_cast hlo
  have hl' := Real.log_le_log (by positivity : 0 < (3 : ℝ)^t) hloR
  rw [Real.log_pow] at hl'
  have hlin : (t : ℝ) + 3 ≤ (2/L) * Real.log n := by
    have h' : (t : ℝ) + 3 ≤ 2*t := by exact_mod_cast (by omega : t+3 ≤ 2*t)
    calc
      _ ≤ 2*(t : ℝ) := h'
      _ ≤ 2 * Real.log n / L := (le_div_iff₀ hL).mpr (by dsimp [L]; linarith)
      _ = _ := by ring
  have hnn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  calc
    _ ≤ ((t : ℝ)+3)^3 := by exact_mod_cast hncard
    _ ≤ ((2/L) * Real.log n)^3 := by gcongr
    _ = _ := by norm_num [mul_pow] <;> ring

end W69Cubic
