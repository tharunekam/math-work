import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Instances.Real.Lemmas

/-! A multiplicative comparison at every integer precision gives a real ratio limit. -/
namespace Ramsey552.ExtremalRatios
open Filter
open scoped Topology

theorem tends_to_one (E R : Nat → Int)
    (compare : ∀ d : Nat, ∃ N, ∀ n≥N, 0<R n ∧ R n≤E n ∧ (d:Int)*E n≤(d+1)*R n) :
    Tendsto (fun n => (E n : ℝ) / (R n : ℝ)) atTop (𝓝 1) := by
  apply Metric.tendsto_atTop.mpr
  intro ε pos
  obtain ⟨d,hd⟩ := exists_nat_gt (1/ε)
  have dpos : 0<(d:ℝ) := lt_trans (by positivity : 0<1/ε) hd
  have small : 1/(d:ℝ)<ε := (div_lt_iff₀ dpos).mpr (by
    simpa only [mul_comm ε] using (div_lt_iff₀ pos).mp hd)
  obtain ⟨N,hN⟩ := compare d
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨positive,lower,upper⟩ := hN n hn
  have Rpos : 0<(R n:ℝ) := by exact_mod_cast positive
  have Ege : (R n:ℝ)≤(E n:ℝ) := by exact_mod_cast lower
  have scaled : (d:ℝ)*(E n:ℝ)≤((d:ℝ)+1)*(R n:ℝ) := by exact_mod_cast upper
  have left : 1≤(E n:ℝ)/(R n:ℝ) := (le_div_iff₀ Rpos).mpr (by simpa using Ege)
  have right : (E n:ℝ)/(R n:ℝ)≤((d:ℝ)+1)/d := (div_le_div_iff₀ Rpos dpos).mpr (by
    calc
      (E n:ℝ)*(d:ℝ) = (d:ℝ)*(E n:ℝ) := mul_comm _ _
      _ ≤ _ := scaled)
  have expand : ((d:ℝ)+1)/d=1+1/(d:ℝ) := by
    field_simp [ne_of_gt dpos] <;> ring
  change dist ((E n:ℝ)/(R n:ℝ)) 1 < ε
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr left)]
  linarith only [right,expand,small]

#print axioms tends_to_one
end Ramsey552.ExtremalRatios
