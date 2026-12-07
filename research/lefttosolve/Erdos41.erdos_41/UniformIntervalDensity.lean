module
prelude
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.MetricSpace.Pseudo.Basic

@[expose] public section
namespace Erdos41.UniformIntervalDensity
open Filter

/-- Integer tests uniform in interval location imply actual real uniform convergence. -/
theorem convergence {ι : Type} (c : Nat → ι → Nat)
    (tests : ∀ p : Nat, ∃ n : Nat, ∀ H, n ≤ H → ∀ x, p * c H x ≤ H) :
    TendstoUniformly (fun H x => (c H x : ℝ) / ((H+1 : Nat) : ℝ))
      (fun _ => (0:ℝ)) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hp
  obtain ⟨p,hp'⟩ := exists_nat_gt (1/ε)
  have rp : (0:ℝ) < p := lt_trans (one_div_pos.mpr hp) hp'
  have inv : (1:ℝ)/p < ε := (div_lt_iff₀ rp).mpr (by
    have := (div_lt_iff₀ hp).mp hp'
    simpa only [mul_comm] using this)
  obtain ⟨n,late⟩ := tests p
  refine eventually_atTop.mpr ⟨n,?_⟩
  intro H hH x
  have count : p * c H x ≤ H+1 := Nat.le_trans (late H hH x) (Nat.le_succ _)
  have realBound : (p:ℝ)*(c H x:ℝ) ≤ ((H+1 : Nat) : ℝ) := by exact_mod_cast count
  have denom : (0:ℝ) < ((H+1 : Nat) : ℝ) := by exact_mod_cast Nat.zero_lt_succ H
  have ratio : (c H x:ℝ)/((H+1:Nat):ℝ) ≤ (1:ℝ)/p :=
    (div_le_div_iff₀ denom rp).mpr (by
      rw [mul_comm (c H x : ℝ) (p:ℝ), one_mul]
      exact realBound)
  rw [dist_comm]
  simpa only [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) denom.le)]
    using ratio.trans_lt inv

end Erdos41.UniformIntervalDensity
#print axioms Erdos41.UniformIntervalDensity.convergence
