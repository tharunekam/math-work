import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! Directed rational bounds for the closed reference exponent of François Brunel's
Erdős 687 archive. The integer grid majorizes the first 1024 harmonic summands.
All finite arithmetic uses the Lean kernel. -/

namespace W388ReferenceRational
open Finset

private def grid : ℕ := 10^12

private def ceilingSum : ℕ → ℕ
  | 0 => 0
  | n + 1 => ceilingSum n + (grid / (n+1) + 1)

private theorem harmonic_upper (n : ℕ) :
    (harmonic n : ℝ) * (grid : ℝ) ≤ (ceilingSum n : ℝ) := by
  induction n with
  | zero => simp [ceilingSum, harmonic_zero]
  | succ n ih =>
    have hp : (0:ℝ) < ((n+1 : ℕ):ℝ) := by positivity
    have divNat : grid < (grid / (n+1) + 1) * (n+1) :=
      (Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).1 (Nat.lt_succ_self _)
    have tm : (grid:ℝ) < ((grid / (n+1) + 1 : ℕ):ℝ) * ((n+1:ℕ):ℝ) := by
      exact_mod_cast divNat
    have hterm := (div_lt_iff₀ hp).2 tm
    have summand : ((n+1:ℕ):ℝ)⁻¹*(grid:ℝ) ≤ ((grid/(n+1)+1:ℕ):ℝ) := by
      rw [mul_comm, ← div_eq_mul_inv]
      exact hterm.le
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, add_mul]
    change _ ≤ ((ceilingSum n + (grid / (n+1) + 1) : ℕ):ℝ)
    simpa only [Nat.cast_add, Nat.cast_one] using add_le_add ih summand

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem grid_check : ceilingSum 1024 * 50000 < 375459 * grid := by decide +kernel

private theorem harmonic_1024 : (harmonic 1024 : ℝ) < 375459/50000 := by
  have c : (ceilingSum 1024:ℝ)*50000 < 375459*(grid:ℝ) := by exact_mod_cast grid_check
  have maj := harmonic_upper 1024
  have eqGrid : (grid:ℝ) = 1000000000000 := by norm_num [grid]
  rw [eqGrid] at c maj
  linarith

private theorem log_lower : (57771/100000:ℝ) < Real.log (891/500) := by
  have h := Real.sum_range_le_log_div (x := (391/1391:ℝ)) (by norm_num) (by norm_num) 5
  have quotient : (1+(391/1391:ℝ))/(1-391/1391) = 891/500 := by norm_num
  rw [quotient] at h
  have lower : (57771/200000:ℝ) <
      ∑ i ∈ range 5, (391/1391:ℝ)^(2*i+1)/(2*(i:ℝ)+1) := by
    norm_num [sum_range_succ]
  linarith

theorem exp_gamma_upper : Real.exp Real.eulerMascheroniConstant < 891/500 := by
  apply (Real.lt_log_iff_exp_lt (by norm_num)).mp
  apply lt_trans _ log_lower
  have hi := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 1024
  change Real.eulerMascheroniConstant < (harmonic 1024:ℝ)-Real.log (1024:ℝ) at hi
  have lp : Real.log (1024:ℝ) = 10*Real.log 2 := by
    rw [show (1024:ℝ)=(2:ℝ)^10 by norm_num, Real.log_pow]
    norm_num
  rw [lp] at hi
  linarith [harmonic_1024, Real.log_two_gt_d9]

theorem reference_lower : (157/1000:ℝ) <
    2*(47/24-3*Real.log 2+(Real.log 2)^2)/
      (4*(Real.exp Real.eulerMascheroniConstant)^2-4*Real.exp Real.eulerMascheroniConstant-1) := by
  let E := Real.exp Real.eulerMascheroniConstant
  have low : 3/2 < E := by
    have h := Real.add_one_le_exp Real.eulerMascheroniConstant
    dsimp [E]
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have high : E < 891/500 := exp_gamma_upper
  have cp : 0 < 4*E^2-4*E-1 := by nlinarith [sq_nonneg (E-3/2)]
  have cm : 4*E^2-4*E-1 < 4*(891/500:ℝ)^2-4*(891/500)-1 := by
    nlinarith [mul_pos (sub_pos.mpr high) (show 0 < 891/500+E-1 by linarith)]
  have il : (3593/10000:ℝ) < 47/24-3*Real.log 2+(Real.log 2)^2 := by
    nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9, sq_nonneg (Real.log 2 - 6931471803/10000000000)]
  apply (lt_div_iff₀ cp).2
  linarith

#print axioms exp_gamma_upper
#print axioms reference_lower
end W388ReferenceRational
