module
prelude
public import GapGrowthDichotomy
public import FewGapsForceZero

@[expose] public section
namespace Erdos41.TwoSidedGapPrice
open FullForwardGapCount GapConcentrationZero

/-- A counterexample forces fixed lower and upper two-thirds power bounds on the full gap set. -/
theorem alternative (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A) :
    Filter.atTop.liminf (fun H : Nat => ((A ∩ Set.Icc 1 H).ncard : ℝ)/(H:ℝ)^(1/3:ℝ))=0 ∨
      ∃ c C n : Nat, (∀ H : Nat,n≤H → H^2≤c*(cumulative A H)^3) ∧
        ∀ K H : Nat,(gaps A K H)^3≤C*(H+1)^2 := by
  classical
  by_cases zero : Filter.atTop.liminf (fun H : Nat =>
    ((A ∩ Set.Icc 1 H).ncard : ℝ)/(H:ℝ)^(1/3:ℝ))=0
  · exact Or.inl zero
  have low : ¬ ∀ c n : Nat, ∃ H,n≤H ∧ c*(cumulative A H)^3<H^2 := by
    intro few
    exact zero (FewGapsForceZero.zero A B few)
  push Not at low
  obtain ⟨c,n,lb⟩ := low
  obtain ⟨C,ub⟩ := (GapGrowthDichotomy.alternative A B).resolve_left zero
  exact Or.inr ⟨c,C,n,lb,ub⟩

end Erdos41.TwoSidedGapPrice
#print axioms Erdos41.TwoSidedGapPrice.alternative
