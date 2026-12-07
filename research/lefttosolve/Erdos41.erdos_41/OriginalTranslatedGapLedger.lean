module
prelude
public import FormalConjectures.ErdosProblems.«41»
public import FullForwardGapLedger

@[expose] public section
namespace Erdos41.OriginalTranslatedGapLedger
open FullForwardGapLedger ForwardGapIncidences

theorem translated (A : Set Nat) (B : NtupleCondition A 3)
    (T : Finset Nat) (old : ∀ a ∈ T, a∈A) (q R : Nat) :
    (∑ a ∈ T, window A (q+a) R) ≤ 2*R :=
  Erdos41.FullForwardGapLedger.translated A B T old q R

end Erdos41.OriginalTranslatedGapLedger
#print axioms Erdos41.OriginalTranslatedGapLedger.translated
