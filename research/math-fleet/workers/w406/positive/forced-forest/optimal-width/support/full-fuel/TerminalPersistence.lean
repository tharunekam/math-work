import MathFleet.W406.FullFuel

/-! The disputed inequality along TheBarLab's finite-43 recurrence is monotone
after the first terminal state. The integer trace used here is the W406
formalization of the recurrence and W43/W36/W114's finite state data. -/
namespace MathFleet.W406.FullFuel
open Finset MathFleet.W406.RegisteredEndpoint MathFleet.W406.TraceRatio

private theorem weight_positive {s : Position} {ps : List Nat} (run : Run s ps) :
    0 < twiceK s.threes s.support := by
  have nz : (∏ r ∈ s.support, r) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun r hr => (run.support_factors r hr).1.ne_zero)
  exact Nat.mul_pos (by decide : 0 < 2)
    (Nat.mul_pos (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide : (3 : Nat) ≠ 0)))
      (Nat.pos_of_ne_zero nz))

/-- A terminal inequality persists after every arithmetic insertion of a prime. -/
theorem terminal_at_child {s t : Position} {p : Nat} {ps : List Nat}
    (parent : Run s ps) (child : Run t (p :: ps))
    (reached : twiceK s.threes s.support ≤ s.scale) :
    twiceK t.threes t.support ≤ t.scale := by
  apply (registered_terminal_iff child.registered (weight_positive child)).2
  have earlier := (registered_terminal_iff parent.registered (weight_positive parent)).1 reached
  calc
    8889777 * denominators (p :: ps) = (8889777 * denominators ps) * p := by
      simp only [denominators]; ac_rfl
    _ ≤ (8388608 * numerators ps) * p := Nat.mul_le_mul_right p earlier
    _ ≤ (8388608 * numerators ps) * (p+1) := Nat.mul_le_mul_left _ (Nat.le_succ p)
    _ = 8388608 * numerators (p :: ps) := by simp only [numerators]; ac_rfl

/-- A single strict test at a history's endpoint proves strictness at each prefix. -/
theorem nonterminal_of_endpoint {s : Position} {ps : List Nat} (run : Run s ps) :
    s.scale < twiceK s.threes s.support → NonterminalPrefixes s ps := by
  induction run with
  | root =>
    intro strict
    exact .root strict
  | @step s ps p k j U prefix prime above fuel available sub factor ih =>
    intro strict
    have child : Run (next s p k j U) (p :: ps) :=
      .step prefix prime above fuel available sub factor
    have before : s.scale < twiceK s.threes s.support :=
      lt_of_not_ge (fun h => (not_le_of_gt strict) (terminal_at_child prefix child h))
    exact .step (k := k) (j := j) (U := U) (ih before) child strict

#print axioms terminal_at_child
#print axioms nonterminal_of_endpoint
end MathFleet.W406.FullFuel
