module
prelude
public import FormalConjectures.ErdosProblems.«41»
public import TwoSidedGapPrice

@[expose] public section
namespace Erdos41.OriginalTwoSidedGapPrice
open FullForwardGapCount GapConcentrationZero

theorem alternative (A : Set Nat) (B : NtupleCondition A 3) :
    Filter.atTop.liminf (fun H : Nat => ((A ∩ Set.Icc 1 H).ncard : ℝ)/(H:ℝ)^(1/3:ℝ))=0 ∨
      ∃ c C n : Nat, (∀ H : Nat,n≤H → H^2≤c*(cumulative A H)^3) ∧
        ∀ K H : Nat,(gaps A K H)^3≤C*(H+1)^2 :=
  TwoSidedGapPrice.alternative A B

end Erdos41.OriginalTwoSidedGapPrice
#print axioms Erdos41.OriginalTwoSidedGapPrice.alternative
