module
public import RamseyHeightShift
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Tactic.Linarith

public section

namespace Erdos77RankCost

private theorem integer_error_iff (p m n x y : ℕ) (hp : 0<p) (hm : 0<m) (hn : 0<n) :
    p*(x*n)≤p*(y*m)+m*n ↔ (x:ℝ)/m-(y:ℝ)/n≤1/(p:ℝ) := by
  have hp' : (0:ℝ)<p := by exact_mod_cast hp
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  rw [div_sub_div _ _ hm'.ne' hn'.ne', div_le_div_iff₀ (mul_pos hm' hn') hp']
  constructor
  · intro h
    have h' : (p:ℝ)*(x*n)≤(p:ℝ)*(y*m)+(m:ℝ)*n := by exact_mod_cast h
    nlinarith only [h']
  · intro h
    have h' : (p:ℝ)*(x*n)≤(p:ℝ)*(y*m)+(m:ℝ)*n := by nlinarith only [h]
    exact_mod_cast h'

/-- The integer test used by the finite graph proofs is the ordinary
metric Cauchy condition on the normalized real values. -/
theorem ratio_cauchy_iff_real (u : ℕ→ℕ) :
    RatioCauchy u ↔ CauchySeq (fun k : ℕ => (u k:ℝ)/k) := by
  rw [Metric.cauchySeq_iff]
  constructor
  · intro c ε hε
    obtain ⟨t,small⟩ := exists_nat_one_div_lt hε
    obtain ⟨start,h⟩ := c (t+1)
    refine ⟨start+1,?_⟩
    intro m hm n hn
    have mp : 0<m := by omega
    have np : 0<n := by omega
    have up := (integer_error_iff (t+1) m n (u m) (u n) (by omega) mp np).mp
      (h m n (by omega) (by omega))
    have down := (integer_error_iff (t+1) n m (u n) (u m) (by omega) np mp).mp
      (h n m (by omega) (by omega))
    rw [Real.dist_eq,abs_lt]
    simp only [Nat.cast_add,Nat.cast_one] at up down
    exact ⟨by linarith only [down,small],by linarith only [up,small]⟩
  · intro c p
    by_cases zp : p=0
    · subst p
      exact ⟨0,fun m n _ _ => by simp⟩
    have pp : 0<p := by omega
    have pr : (0:ℝ)<p := by exact_mod_cast pp
    obtain ⟨start,h⟩ := c (1/(p:ℝ)) (one_div_pos.mpr pr)
    refine ⟨start+1,?_⟩
    intro m n hm hn
    have dist := h m (by omega) n (by omega)
    rw [Real.dist_eq,abs_lt] at dist
    exact (integer_error_iff p m n (u m) (u n) pp (by omega) (by omega)).mpr dist.2.le

open Filter in
theorem ratio_cauchy_iff_converges (u : ℕ→ℕ) :
    RatioCauchy u ↔ ∃ L : ℝ, Tendsto (fun k : ℕ => (u k:ℝ)/k) atTop (nhds L) := by
  rw [ratio_cauchy_iff_real]
  exact ⟨cauchySeq_tendsto_of_complete,fun ⟨_,h⟩ => h.cauchySeq⟩

end Erdos77RankCost

#print axioms Erdos77RankCost.ratio_cauchy_iff_real
#print axioms Erdos77RankCost.ratio_cauchy_iff_converges
