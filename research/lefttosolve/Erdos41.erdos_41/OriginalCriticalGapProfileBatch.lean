module
prelude
public import FormalConjectures.ErdosProblems.«41»
public import CriticalGapProfileBatch

@[expose] public section
namespace Erdos41.OriginalCriticalGapProfileBatch
open FullForwardGapCount Filter
open scoped Topology

/-- A finite limit for the normalized full positive-difference count suffices for
the original zero conclusion. The limiting value is allowed to be zero. -/
theorem zero_of_limit (A : Set Nat) (B : NtupleCondition A 3) (c : ℝ)
    (limit : Tendsto (CriticalGapLimit.profile A) atTop (𝓝 c)) :
    atTop.liminf (fun H : Nat => ((A ∩ Set.Icc 1 H).ncard : ℝ)/(H:ℝ)^(1/3:ℝ))=0 :=
  CriticalGapConvergence.zero A B c limit

/-- Critical profiles may approach a different positive coefficient on each
late window. No uniform lower bound on those coefficients is assumed. -/
theorem zero_of_flat (A : Set Nat) (B : NtupleCondition A 3)
    (flat : ∀ L n : Nat, ∃ s≥n, 0<s ∧ ∃ c : ℝ, 0<c ∧ ∀ x : Nat,
      s^3≤x → x≤(L+1)*s^3 →
        (c-c/(8*((L:ℝ)+1)))*(x:ℝ)^2 ≤ (cumulative A x:ℝ)^3 ∧
        (cumulative A x:ℝ)^3 ≤ (c+c/(8*((L:ℝ)+1)))*(x:ℝ)^2) :
    atTop.liminf (fun H : Nat => ((A ∩ Set.Icc 1 H).ncard : ℝ)/(H:ℝ)^(1/3:ℝ))=0 :=
  UnboundedGapWindowCoefficients.zero A B flat

end Erdos41.OriginalCriticalGapProfileBatch
#print axioms Erdos41.OriginalCriticalGapProfileBatch.zero_of_limit
#print axioms Erdos41.OriginalCriticalGapProfileBatch.zero_of_flat
