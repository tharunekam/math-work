module
prelude
public import FormalConjectures.ErdosProblems.«41»
public import GapConcentrationZero

@[expose] public section
namespace Erdos41.OriginalGapConcentration

theorem product (A : Set Nat) (B : NtupleCondition A 3) (H K : Nat) :
    ((A ∩ Set.Icc 1 H).ncard-1)*GapConcentrationZero.gaps A K H ≤ 2*(H+H+1) :=
  GapConcentrationZero.product A B H K

theorem counts (A : Set Nat) (B : NtupleCondition A 3)
    (rich : ∀ C n : Nat, ∃ H, n≤H ∧ ∃ K, C*H^2 < (GapConcentrationZero.gaps A K H)^3) :
    ∀ p n : Nat, ∃ H, n≤H ∧ p*(A∩Set.Icc 1 H).ncard^3 < H :=
  GapConcentrationZero.counts A B rich

/-- Unbounded translated concentration at two-thirds power gives the exact counting liminf zero. -/
theorem zero (A : Set Nat) (B : NtupleCondition A 3)
    (rich : ∀ C n : Nat, ∃ H, n≤H ∧ ∃ K, C*H^2 < (GapConcentrationZero.gaps A K H)^3) :
    Filter.atTop.liminf (fun H : Nat => ((A ∩ Set.Icc 1 H).ncard : ℝ)/(H:ℝ)^(1/3:ℝ))=0 :=
  GapConcentrationZero.zero A B rich

end Erdos41.OriginalGapConcentration
#print axioms Erdos41.OriginalGapConcentration.product
#print axioms Erdos41.OriginalGapConcentration.counts
#print axioms Erdos41.OriginalGapConcentration.zero
