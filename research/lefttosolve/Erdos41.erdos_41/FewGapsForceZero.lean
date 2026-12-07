module
prelude
public import FewGapIntegerCounts
public import CofinalZeroRatio

@[expose] public section
namespace Erdos41.FewGapsForceZero
open FullForwardGapCount

theorem zero (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A)
    (few : ∀ C n : Nat, ∃ H, n≤H ∧ C*(cumulative A H)^3 < H^2) :
    Filter.atTop.liminf (fun H : Nat => ((A ∩ Set.Icc 1 H).ncard : ℝ)/(H:ℝ)^(1/3:ℝ))=0 :=
  CofinalZeroRatio.zero _ (fun p _ n => FewGapIntegerCounts.counts A B few p n)

end Erdos41.FewGapsForceZero
#print axioms Erdos41.FewGapsForceZero.zero
