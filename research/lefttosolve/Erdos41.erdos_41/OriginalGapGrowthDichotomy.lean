module
prelude
public import FormalConjectures.ErdosProblems.«41»
public import GapGrowthDichotomy

@[expose] public section
namespace Erdos41.OriginalGapConcentration

/-- A set with nonzero critical counting liminf has a single uniform two-thirds upper
exponent for all intervals of its full positive difference set. -/
theorem alternative (A : Set Nat) (B : NtupleCondition A 3) :
    Filter.atTop.liminf (fun H : Nat => ((A ∩ Set.Icc 1 H).ncard : ℝ)/(H:ℝ)^(1/3:ℝ))=0 ∨
      ∃ C : Nat, ∀ K H : Nat, (GapConcentrationZero.gaps A K H)^3 ≤ C*(H+1)^2 :=
  GapGrowthDichotomy.alternative A B

end Erdos41.OriginalGapConcentration
#print axioms Erdos41.OriginalGapConcentration.alternative
