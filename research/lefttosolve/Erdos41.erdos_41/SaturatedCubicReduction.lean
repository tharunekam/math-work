module
prelude
public import FrontierPositiveObstructions

@[expose] public section
namespace Erdos41.SaturatedCubicReduction

/-- Transfer the canonical finite-search counterexample equivalence to a
normalized maximal range with positive certificates for its complement. -/
theorem transfer {root : Prop}
    (reduction : (¬root) ↔ ∃D,CubicLimitCounterexample.ExistsAt D) :
    (¬root) ↔ ∃(D : Nat) (f : Nat → Nat),FrontierPositiveObstructions.Certificate D f :=
  (reduction.trans CubicLimitCounterexample.bounded_minimax_iff.symm).trans FrontierPositiveObstructions.bounded_iff

theorem obstruction {root : Prop}
    (reduction : (¬root) ↔ ∃D,CubicLimitCounterexample.ExistsAt D) :
    root ↔ ¬∃(D : Nat) (f : Nat → Nat),FrontierPositiveObstructions.Certificate D f := by
  classical
  have h := not_congr (transfer reduction)
  exact (Classical.not_not).symm.trans h

end Erdos41.SaturatedCubicReduction
#print axioms Erdos41.SaturatedCubicReduction.transfer
#print axioms Erdos41.SaturatedCubicReduction.obstruction
