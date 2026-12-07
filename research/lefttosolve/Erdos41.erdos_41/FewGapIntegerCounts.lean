module
prelude
public import FewSiteGaps
public import FewGapCubicSeparation

@[expose] public section
namespace Erdos41.FewGapIntegerCounts
open FullForwardGapCount

/-- Cofinal subcriticality of the entire centered positive difference set forces cofinal
subcriticality of the original positive-site count. -/
theorem counts (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A)
    (few : ∀ C n : Nat, ∃ H, n≤H ∧ C*(cumulative A H)^3 < H^2) :
    ∀ p n : Nat, ∃ H, n≤H ∧ p*(A∩Set.Icc 1 H).ncard^3 < H := by
  intro p n
  obtain ⟨H,large,scarce⟩ := few (216*p^2) (max n (p+1))
  have lb := FewSiteGaps.pairs A B H
  rw [Nat.choose_two_right] at lb
  exact ⟨H,by omega,FewGapCubicSeparation.small _ _ H p (by omega) lb scarce⟩

end Erdos41.FewGapIntegerCounts
#print axioms Erdos41.FewGapIntegerCounts.counts
