module
prelude
public import FormalConjectures.ErdosProblems.«41»
public import FewGapsForceZero

@[expose] public section
namespace Erdos41.OriginalSparseGaps
open FullForwardGapCount

theorem pairs (A : Set Nat) (B : NtupleCondition A 3) (H : Nat) :
    ((A ∩ Set.Icc 1 H).ncard).choose 2 ≤ cumulative A H :=
  FewSiteGaps.pairs A B H

theorem counts (A : Set Nat) (B : NtupleCondition A 3)
    (few : ∀ C n : Nat, ∃ H, n≤H ∧ C*(cumulative A H)^3 < H^2) :
    ∀ p n : Nat, ∃ H, n≤H ∧ p*(A∩Set.Icc 1 H).ncard^3 < H :=
  FewGapIntegerCounts.counts A B few

theorem zero (A : Set Nat) (B : NtupleCondition A 3)
    (few : ∀ C n : Nat, ∃ H, n≤H ∧ C*(cumulative A H)^3 < H^2) :
    Filter.atTop.liminf (fun H : Nat => ((A ∩ Set.Icc 1 H).ncard : ℝ)/(H:ℝ)^(1/3:ℝ))=0 :=
  FewGapsForceZero.zero A B few

end Erdos41.OriginalSparseGaps
#print axioms Erdos41.OriginalSparseGaps.pairs
#print axioms Erdos41.OriginalSparseGaps.counts
#print axioms Erdos41.OriginalSparseGaps.zero
