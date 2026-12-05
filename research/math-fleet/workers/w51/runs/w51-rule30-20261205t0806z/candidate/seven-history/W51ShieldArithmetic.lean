import Init

/-! Exact conversion of the sharpened staircase threshold to a linear
black-fraction condition. These are arithmetic facts independent of the
cellular-automaton certificate. -/

namespace W51.ShieldArithmetic

def budget (j : Nat) := 7*j-j/5+2

theorem sufficient (P r : Nat) (proper : r<P) (enough : 17*P+70≤27*r) :
    budget ((P-r+3)/4)≤r := by
  unfold budget
  omega

theorem obstruction_to_smaller_constant : ∃ P r, r<P ∧ 17*P+69≤27*r ∧
    ¬ budget ((P-r+3)/4)≤r := by
  refine ⟨42,29,?_,?_,?_⟩ <;> decide +kernel

theorem earliest_gain : budget 5=36 ∧ 36<7*5+2 := by decide +kernel

#print axioms sufficient
#print axioms obstruction_to_smaller_constant
#print axioms earliest_gain
end W51.ShieldArithmetic
