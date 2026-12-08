module

public import OffsetGap
public import ExactRepresentation

public section
namespace A154258.SegmentedPrimeCover
open A154258.Bits

/-- No fixed finite shift budget covers an infinite tail of Sun's original problem.
Indeed, it fails throughout arbitrarily long intervals starting above any chosen threshold. -/
theorem arbitrarily_long_gaps_for_original_budget (cap length threshold : Nat) :
    ∃ start : Nat, threshold ≤ start ∧ ∀ j ≤ length, ¬ OriginalBounded cap (start+j) := by
  obtain ⟨start,lower,allOffsets⟩ :=
    A154258.OffsetBudget.long_runs_force_unbounded_shifts cap length threshold
  refine ⟨start,lower,?_⟩
  intro j hj witness
  obtain ⟨p,s,t,prime,_,_,_,_,budget,eq⟩ := witness
  obtain ⟨d,hd,dp,div⟩ := allOffsets j hj (Nat.fib s + Nat.fib t^2) budget
  have value : start+j-(Nat.fib s+Nat.fib t^2) = p := by omega
  rw [value] at dp div
  obtain ⟨k,product⟩ := div
  rcases ((Core.prime_iff_unit_factors p).mp prime).2 d k product.symm with one | one
  · omega
  · rw [one,Nat.mul_one] at product
    omega

#print axioms arbitrarily_long_gaps_for_original_budget
end A154258.SegmentedPrimeCover
