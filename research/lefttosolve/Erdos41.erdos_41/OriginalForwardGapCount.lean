module
prelude
public import FormalConjectures.ErdosProblems.«41»
public import FullForwardGapCount

@[expose] public section
namespace Erdos41.OriginalForwardGapLedger

theorem sum (A : Set Nat) (B : NtupleCondition A 3)
    (T : Finset Nat) (old : ∀ a ∈ T, a∈A) (R : Nat) :
    (∑ a ∈ T,FullForwardGapLedger.window A a R) ≤ 2*R :=
  FullForwardGapLedger.sum A B T old R

end Erdos41.OriginalForwardGapLedger
namespace Erdos41.OriginalForwardGapCount

/-- A common, location-independent budget for all forward increments of the full positive-gap
counting function at any finite family of anchors. -/
theorem sum (A : Set Nat) (B : NtupleCondition A 3)
    (T : Finset Nat) (old : ∀ a ∈ T,a∈A) (R : Nat) :
    (∑ a ∈ T,(FullForwardGapCount.cumulative A (a+R)-FullForwardGapCount.cumulative A a)) ≤ 2*R :=
  FullForwardGapCount.sum A B T old R

end Erdos41.OriginalForwardGapCount
#print axioms Erdos41.OriginalForwardGapLedger.sum
#print axioms Erdos41.OriginalForwardGapCount.sum
