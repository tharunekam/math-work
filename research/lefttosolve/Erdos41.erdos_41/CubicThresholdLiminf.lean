module

prelude
public import CubicThresholdUpstream
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.LiminfLimsup

@[expose] public section
namespace Erdos41.CubicThresholdLiminf
open Filter Set

/-- Upper bound on precisely the real-valued liminf occurring in the
original theorem, for every infinite set satisfying its NtupleCondition. -/
theorem bound (A : Set ℕ) (h_triple : NtupleCondition A 3) (h_infinite : A.Infinite) :
    Filter.atTop.liminf (fun N => (A∩Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ))≤
      (1000/1089:ℝ)^(1/3:ℝ) := by
  exact CountingPriceBridge.real_bound A 1089 1000 (by decide) (CubicThresholdUpstream.counts A h_triple h_infinite)

theorem below_one (A : Set ℕ) (h_triple : NtupleCondition A 3) (h_infinite : A.Infinite) :
    Filter.atTop.liminf (fun N => (A∩Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ))<1 := by
  exact lt_of_le_of_lt (bound A h_triple h_infinite)
    (Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num))

end Erdos41.CubicThresholdLiminf
#print axioms Erdos41.CubicThresholdLiminf.bound
#print axioms Erdos41.CubicThresholdLiminf.below_one
