import RamseyPaleyAutomaton
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace Erdos77PaleyAutomaton

open Filter
open scoped Topology

private noncomputable def root : ℝ := 2 + Real.sqrt 5

private theorem root_recurrence (n : ℕ) : root ^ (n+2) = 4*root^(n+1)+root^n := by
  have h : root^2 = 4*root+1 := by
    dsimp [root]
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (5:ℝ))]
  rw [pow_add,h,pow_succ]
  ring

/-- Two-sided finite bounds on the size of the explicit prefix automaton code. -/
theorem automaton_sandwich (n : ℕ) :
    (1/2:ℝ)*(2+Real.sqrt 5)^n ≤ count n ∧ (count n:ℝ) ≤ (2+Real.sqrt 5)^n := by
  change (1/2:ℝ)*root^n ≤ count n ∧ (count n:ℝ) ≤ root^n
  induction n using Nat.twoStepInduction with
  | zero => rw [counts.1]; norm_num
  | one =>
    rw [counts.2.1,pow_one]
    have hs := Real.sq_sqrt (by norm_num : 0 ≤ (5:ℝ))
    have hn := Real.sqrt_nonneg (5:ℝ)
    dsimp [root]
    constructor <;> norm_num <;> nlinarith
  | more n a b =>
    rw [counts.2.2,root_recurrence]
    push_cast
    constructor <;> linarith [a.1,a.2,b.1,b.2]

/-- Root growth of the explicit ordinary list-one codes on the actual 12 outsiders. -/
theorem automaton_rate :
    Tendsto (fun n : ℕ => (count n : ℝ)^(n:ℝ)⁻¹) atTop (𝓝 (2+Real.sqrt 5)) := by
  have hb : 0 ≤ root := by dsimp [root]; positivity
  have hc : Tendsto (fun n : ℕ => (1/2:ℝ)^(n:ℝ)⁻¹) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
    have hcont : ContinuousAt (fun x : ℝ => (1/2:ℝ)^x) 0 :=
      Real.continuousAt_const_rpow (by norm_num)
    simpa only [Real.rpow_zero] using hcont.tendsto.comp h0
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun n : ℕ => (1/2:ℝ)^(n:ℝ)⁻¹*root) atTop (𝓝 root) by
      simpa only [one_mul] using hc.mul_const root)
    (tendsto_const_nhds (x := root))
  · filter_upwards [eventually_ne_atTop 0] with n hn
    have h := Real.rpow_le_rpow (mul_nonneg (by norm_num) (pow_nonneg hb n))
      (automaton_sandwich n).1 (inv_nonneg.mpr (Nat.cast_nonneg n))
    simpa only [Real.mul_rpow (by norm_num : 0 ≤ (1/2:ℝ)) (pow_nonneg hb n),
      Real.pow_rpow_inv_natCast hb hn] using h
  · filter_upwards [eventually_ne_atTop 0] with n hn
    have h := Real.rpow_le_rpow (Nat.cast_nonneg (count n)) (automaton_sandwich n).2
      (inv_nonneg.mpr (Nat.cast_nonneg n))
    simpa only [Real.pow_rpow_inv_natCast hb hn] using h

end Erdos77PaleyAutomaton

#print axioms Erdos77PaleyAutomaton.automaton_sandwich
#print axioms Erdos77PaleyAutomaton.automaton_rate
