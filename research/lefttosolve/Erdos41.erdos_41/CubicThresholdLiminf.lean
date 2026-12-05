module

prelude
public import CubicThresholdUpstream
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.LiminfLimsup

@[expose] public section
namespace Erdos41.CubicThresholdLiminf
open Filter Set

private theorem ratio (k N : ℕ) (positive : 0<N) (cap : 1089*k^3≤1000*N) :
    (k:ℝ)/(N:ℝ)^(1/3:ℝ)≤(1000/1089:ℝ)^(1/3:ℝ) := by
  have h : 1089*(k:ℝ)^3≤1000*(N:ℝ) := by exact_mod_cast cap
  have base : (k:ℝ)^3≤(1000/1089:ℝ)*(N:ℝ) := by linarith
  have compare := Real.rpow_le_rpow (by positivity : 0≤(k:ℝ)^3) base (by norm_num : (0:ℝ)≤1/3)
  have root : ((k:ℝ)^3)^(1/3:ℝ)=(k:ℝ) := by
    simpa only [one_div] using
      (Real.pow_rpow_inv_natCast (n:=3) (x:=(k:ℝ)) (by positivity) (by decide))
  rw [root,Real.mul_rpow (by norm_num) (by positivity)] at compare
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast positive) _)).2 compare

/-- Upper bound on precisely the real-valued liminf occurring in the
original theorem, for every infinite set satisfying its NtupleCondition. -/
theorem bound (A : Set ℕ) (h_triple : NtupleCondition A 3) (h_infinite : A.Infinite) :
    Filter.atTop.liminf (fun N => (A∩Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ))≤
      (1000/1089:ℝ)^(1/3:ℝ) := by
  apply Filter.liminf_le_of_frequently_le
  · apply Filter.frequently_atTop.mpr
    intro n
    obtain ⟨N,le,strict⟩ := CubicThresholdUpstream.counts A h_triple h_infinite (n+1)
    exact ⟨N,by omega,ratio _ N (by omega) strict.le⟩
  · refine ⟨0,Filter.Eventually.of_forall (fun N => ?_)⟩
    exact div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem below_one (A : Set ℕ) (h_triple : NtupleCondition A 3) (h_infinite : A.Infinite) :
    Filter.atTop.liminf (fun N => (A∩Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ))<1 := by
  exact lt_of_le_of_lt (bound A h_triple h_infinite)
    (Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num))

end Erdos41.CubicThresholdLiminf
#print axioms Erdos41.CubicThresholdLiminf.bound
#print axioms Erdos41.CubicThresholdLiminf.below_one
