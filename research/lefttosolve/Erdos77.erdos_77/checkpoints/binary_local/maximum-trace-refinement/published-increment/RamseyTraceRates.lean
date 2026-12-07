import RamseyRunningTrace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Erdos77SplitTrace

open SimpleGraph Filter
open scoped Topology

/-- Positive graph profile with a harmless convention at the empty prefix. -/
noncomputable def profileMass (n : ℕ) : ℕ := max 1 (runningProfile n)

theorem profileMass_comparison (n : ℕ) :
    profileMass n≤diagonalRamsey (n+1) ∧
    diagonalRamsey (n+1)≤(n+2)^2*profileMass n := by
  have bounds := canonical_running_profile n
  have mass : 1≤profileMass n := le_max_left _ _
  have middle : runningProfile n≤profileMass n := le_max_right _ _
  have rpos := Erdos77Bounds.le_diagonalRamsey (n+1)
  have base : diagonalRamsey 1≤4 := by simpa using Erdos77Bounds.diagonalRamsey_le_four_pow 1
  constructor
  · exact max_le (by omega) bounds.1
  · calc
      diagonalRamsey (n+1)≤diagonalRamsey 1+n^2*runningProfile n := bounds.2
      _ ≤ 4*profileMass n+n^2*profileMass n := Nat.add_le_add
        (base.trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left 4 mass))
        (Nat.mul_le_mul_left _ middle)
      _ = (4+n^2)*profileMass n := (Nat.add_mul ..).symm
      _ ≤ (n+2)^2*profileMass n := Nat.mul_le_mul_right _ (by nlinarith)

noncomputable def profileLogRate (n : ℕ) : ℝ := Real.log (profileMass n)/((n:ℝ)+1)
noncomputable def actualLogRate (n : ℕ) : ℝ := Real.log (diagonalRamsey (n+1))/((n:ℝ)+1)

theorem profileLogRate_gap (n : ℕ) : 0≤actualLogRate n-profileLogRate n ∧
    actualLogRate n-profileLogRate n≤2*Real.log ((n:ℝ)+2)/((n:ℝ)+1) := by
  have bound := profileMass_comparison n
  have positive : 0<((profileMass n : ℕ):ℝ) := by
    exact_mod_cast (show 0<profileMass n from lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  have low : (profileMass n : ℝ)≤(diagonalRamsey (n+1) : ℝ) := by exact_mod_cast bound.1
  have high : (diagonalRamsey (n+1) : ℝ)≤((n:ℝ)+2)^2*(profileMass n : ℝ) := by exact_mod_cast bound.2
  have logLo := Real.log_le_log positive low
  have logHi := Real.log_le_log (positive.trans_le low) high
  rw [Real.log_mul (by positivity) (ne_of_gt positive),Real.log_pow] at logHi
  unfold actualLogRate profileLogRate
  rw [←sub_div]
  exact ⟨div_nonneg (by linarith) (by positivity),
    div_le_div_of_nonneg_right (by linarith) (by positivity)⟩

theorem profileLogRate_gap_tendsto :
    Tendsto (fun n : ℕ => actualLogRate n-profileLogRate n) atTop (𝓝 0) := by
  have plus : Tendsto (fun n : ℕ => n+2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro m
    filter_upwards [eventually_ge_atTop m] with n h
    omega
  have realPlus : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_ofNat] using
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).comp plus
  have raw := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 (by norm_num)).comp realPlus
  have half : Tendsto (fun n : ℕ => Real.log ((n:ℝ)+2)/((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,pow_one,one_mul,add_assoc,show (2:ℝ)+(-1)=1 by norm_num] using raw
  have upper : Tendsto (fun n : ℕ => 2*Real.log ((n:ℝ)+2)/((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa only [←mul_div_assoc,mul_zero] using (tendsto_const_nhds (x:= (2:ℝ))).mul half
  exact squeeze_zero (fun n => (profileLogRate_gap n).1) (fun n => (profileLogRate_gap n).2) upper

theorem profileLogRate_tendsto_iff (L : ℝ) :
    Tendsto actualLogRate atTop (𝓝 L) ↔ Tendsto profileLogRate atTop (𝓝 L) := by
  constructor
  · intro h
    have out := h.sub profileLogRate_gap_tendsto
    have eq : (fun n : ℕ => actualLogRate n-(actualLogRate n-profileLogRate n))=profileLogRate := by
      funext n
      ring
    simpa only [eq,sub_zero] using out
  · intro h
    have out := h.add profileLogRate_gap_tendsto
    have eq : (fun n : ℕ => profileLogRate n+(actualLogRate n-profileLogRate n))=actualLogRate := by
      funext n
      ring
    simpa only [eq,add_zero] using out

private theorem exp_logRate_iff (u : ℕ → ℝ) (L : ℝ) (hL : 0<L) :
    Tendsto (fun n => Real.exp (u n)) atTop (𝓝 L) ↔ Tendsto u atTop (𝓝 (Real.log L)) := by
  constructor
  · intro h
    simpa only [Function.comp_def,Real.log_exp] using (Real.continuousAt_log hL.ne').tendsto.comp h
  · intro h
    simpa only [Function.comp_def,Real.exp_log hL] using Real.continuous_exp.continuousAt.tendsto.comp h

/-- Positive target values in the registered diagonal-root question are
exactly the positive target values of the running minimal-trace root.
The index is n+1 so both sides use the whole positive tail. -/
theorem critical_trace_root_iff (L : ℝ) (hL : 0<L) :
    Tendsto (fun n : ℕ => (diagonalRamsey (n+1):ℝ)^(((n:ℝ)+1)⁻¹)) atTop (𝓝 L) ↔
    Tendsto (fun n : ℕ => (profileMass n:ℝ)^(((n:ℝ)+1)⁻¹)) atTop (𝓝 L) := by
  have actual (n : ℕ) : (diagonalRamsey (n+1):ℝ)^(((n:ℝ)+1)⁻¹)=Real.exp (actualLogRate n) := by
    have pos : 0<(diagonalRamsey (n+1):ℝ) := by
      exact_mod_cast (show 0<diagonalRamsey (n+1) from (Nat.zero_lt_succ n).trans_le
        (Erdos77Bounds.le_diagonalRamsey (n+1)))
    simp only [Real.rpow_def_of_pos pos,actualLogRate,div_eq_mul_inv]
  have profile (n : ℕ) : (profileMass n:ℝ)^(((n:ℝ)+1)⁻¹)=Real.exp (profileLogRate n) := by
    have pos : 0<(profileMass n:ℝ) := by
      exact_mod_cast (show 0<profileMass n from lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    simp only [Real.rpow_def_of_pos pos,profileLogRate,div_eq_mul_inv]
  simp only [actual,profile]
  exact (exp_logRate_iff actualLogRate L hL).trans
    ((profileLogRate_tendsto_iff (Real.log L)).trans (exp_logRate_iff profileLogRate L hL).symm)

end Erdos77SplitTrace

#print axioms Erdos77SplitTrace.profileMass_comparison
#print axioms Erdos77SplitTrace.profileLogRate_gap
#print axioms Erdos77SplitTrace.profileLogRate_gap_tendsto
#print axioms Erdos77SplitTrace.profileLogRate_tendsto_iff
#print axioms Erdos77SplitTrace.critical_trace_root_iff
