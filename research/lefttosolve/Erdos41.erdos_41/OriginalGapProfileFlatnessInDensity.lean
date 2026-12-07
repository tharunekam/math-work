module
prelude
public import FormalConjectures.ErdosProblems.«41»
public import GapProfileFlatnessInDensity

@[expose] public section
namespace Erdos41.OriginalGapProfileFlatnessInDensity
open GapProfileFlatnessInDensity
open FullForwardGapCount

theorem counts (A : Set Nat) (B : NtupleCondition A 3) (profiles : flat A)
    (p n : Nat) : ∃ H, n≤H ∧ p*(A ∩ Set.Icc 1 H).ncard^3 < H :=
  Erdos41.GapProfileFlatnessInDensity.counts A B profiles p n

theorem zero (A : Set Nat) (B : NtupleCondition A 3) (profiles : flat A) :
    Filter.atTop.liminf (fun H : Nat => ((A ∩ Set.Icc 1 H).ncard : ℝ)/(H:ℝ)^(1/3:ℝ))=0 :=
  Erdos41.GapProfileFlatnessInDensity.zero A B profiles

end Erdos41.OriginalGapProfileFlatnessInDensity
#print axioms Erdos41.OriginalGapProfileFlatnessInDensity.counts
#print axioms Erdos41.OriginalGapProfileFlatnessInDensity.zero
