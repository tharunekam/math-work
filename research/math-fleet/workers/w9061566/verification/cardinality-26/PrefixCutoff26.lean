module
public import PrefixClosed
public import PrefixSemantics

@[expose] public section
namespace Erdos28.PrefixCutoff

/-- Ordinary additive coverage through 61 exceeds one of the two collision
budgets imposed by a 26-point basis of the interval 0,...,328. -/
theorem prefix_collision_lower_bound (choose : Nat → Bool)
    (covers : ∀ i < 62, ∃ a, choose a = true ∧ ∃ b, choose b = true ∧ a+b=i) :
    22 < (follow choose 62).totalRepeats ∨ 5 < (follow choose 62).oddRepeats :=
  violations_of_closed cutoff26_closed choose
    (fun i hi => covering_step_of_sum choose i (covers i hi))

#print axioms prefix_collision_lower_bound
end Erdos28.PrefixCutoff
