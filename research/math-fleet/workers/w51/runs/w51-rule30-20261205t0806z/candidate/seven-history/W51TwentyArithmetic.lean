import Init

/-! Exact arithmetic for the twenty-cell moving-pair coefficient.
The numerical transition potential has range zero through eighteen and
satisfies a weight of ninety-five for eleven time units. -/

namespace W51.TwentyArithmetic

def budget (j : Nat) : Nat := (73*j+40)/11

theorem ready (r j k : Nat) (long : budget j≤r) (before : k<j) :
    (95*(k+1)+18)/11≤r+2*k := by
  unfold budget at long
  omega

theorem sufficient (P r : Nat) (proper : r<P) (enough : 73*P+336≤117*r) :
    budget ((P-r+3)/4)≤r := by
  unfold budget
  omega

theorem least_constant : ∃ P r, r<P ∧ 73*P+335≤117*r ∧
    ¬budget ((P-r+3)/4)≤r := by
  refine ⟨106,69,?_,?_,?_⟩ <;> decide +kernel

theorem strict_asymptotic_gain : 95*3<26*11 := by decide +kernel

#print axioms budget
#print axioms ready
#print axioms sufficient
#print axioms least_constant
#print axioms strict_asymptotic_gain
end W51.TwentyArithmetic
