import Init

/-! Arithmetic for the twenty-six-over-three pair deadline.
The linear black-fraction condition has the least integral constant
for this sufficient run-length threshold. -/

namespace W51.MovingPairArithmetic

def budget (j : Nat) : Nat := (20*j+10)/3

theorem ready (r j k : Nat) (long : budget j≤r) (before : k<j) :
    (26*(k+1)+4)/3≤r+2*k := by
  unfold budget at long
  omega

theorem sufficient (P r : Nat) (proper : r<P) (enough : 5*P+23≤8*r) :
    budget ((P-r+3)/4)≤r := by
  unfold budget
  omega

theorem optimal_integer_constant : ∃ P r, r<P ∧ 5*P+22≤8*r ∧
    ¬budget ((P-r+3)/4)≤r := by
  refine ⟨42,29,?_,?_,?_⟩ <;> decide +kernel

theorem eight_pairs : budget 8=56 := by decide +kernel

#print axioms budget
#print axioms ready
#print axioms sufficient
#print axioms optimal_integer_constant
#print axioms eight_pairs
end W51.MovingPairArithmetic
