import ErdosFirstMomentFinite
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace Erdos77FirstMoment

open Filter Erdos77Bounds
open scoped Topology

noncomputable def lowerCurve (n : ℕ) : ℝ :=
  (2:ℝ)^((1:ℝ)/2-(3/2)/(n:ℝ))

theorem lowerCurve_le_normalized {n : ℕ} (large : 4≤n) :
    lowerCurve n≤normalizedRamseyRoot n := by
  let t:=(n-2)/2
  have ht:0<t:=by dsimp [t];omega
  have hk:2*t+2≤n:=by dsimp [t];omega
  have near:n≤2*t+3:=by dsimp [t];omega
  have nearR:(n:ℝ)≤2*(t:ℝ)+3:=by exact_mod_cast near
  have low:(2:ℝ)^t≤(SimpleGraph.diagonalRamsey n:ℝ):=by
    exact_mod_cast Nat.le_of_lt (two_pow_lt_diagonalRamsey t n ht hk)
  have pos:(0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  have ex:(1:ℝ)/2-(3/2)/(n:ℝ)≤(t:ℝ)*(1/(n:ℝ)):=by
    calc
      (1:ℝ)/2-(3/2)/(n:ℝ)=((n:ℝ)-3)/(2*(n:ℝ)) := by field_simp <;> ring
      _ ≤ (2*(t:ℝ))/(2*(n:ℝ)) := (div_le_div_iff_of_pos_right (by positivity)).2 (by linarith)
      _ = (t:ℝ)*(1/(n:ℝ)) := by field_simp <;> ring
  calc
    lowerCurve n≤(2:ℝ)^((t:ℝ)*(1/(n:ℝ))) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ex
    _ = ((2:ℝ)^t)^(1/(n:ℝ)) := by rw [Real.rpow_mul (by norm_num : (0:ℝ)≤2),Real.rpow_natCast]
    _ ≤ normalizedRamseyRoot n := Real.rpow_le_rpow (by positivity) low (by positivity)

theorem lowerCurve_tendsto : Tendsto lowerCurve atTop (𝓝 (Real.sqrt 2)) := by
  have exponent : Tendsto (fun n : ℕ => (1:ℝ)/2-(3/2)/(n:ℝ)) atTop (𝓝 (1/2)) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x:=(1:ℝ)/2)).sub (tendsto_const_div_atTop_nhds_zero_nat (3/2:ℝ))
  rw [Real.sqrt_eq_rpow]
  exact (Real.continuousAt_const_rpow (by norm_num : (2:ℝ)≠0)).tendsto.comp exponent

/-- The classical first-moment bound places the lower endpoint of the
exact Erdős 77 root cluster interval at or above the square root of two. -/
theorem sqrt_two_le_ramsey_liminf :
    Real.sqrt 2≤Filter.liminf (fun n : ℕ => (SimpleGraph.diagonalRamsey n:ℝ)^(1/(n:ℝ))) atTop := by
  change Real.sqrt 2≤Filter.liminf normalizedRamseyRoot atTop
  have ub : (atTop : Filter ℕ).IsBoundedUnder (·≤·) normalizedRamseyRoot :=
    isBoundedUnder_of ⟨4,fun n => (normalizedRamseyRoot_mem_Icc n).2⟩
  have lb : (atTop : Filter ℕ).IsBoundedUnder (·≥·) normalizedRamseyRoot :=
    isBoundedUnder_of ⟨1,fun n => (normalizedRamseyRoot_mem_Icc n).1⟩
  apply (le_liminf_iff ub.isCoboundedUnder_ge lb).mpr
  intro y hy
  have a : ∀ᶠ n : ℕ in atTop,y<lowerCurve n := lowerCurve_tendsto.eventually (eventually_gt_nhds hy)
  filter_upwards [a,eventually_ge_atTop 4] with n hn large
  exact lt_of_lt_of_le hn (lowerCurve_le_normalized large)

end Erdos77FirstMoment

#print axioms Erdos77FirstMoment.lowerCurve_le_normalized
#print axioms Erdos77FirstMoment.lowerCurve_tendsto
#print axioms Erdos77FirstMoment.sqrt_two_le_ramsey_liminf
