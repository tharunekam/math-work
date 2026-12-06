import Init

/-! Readiness arithmetic for a 17/2 moving-pair deadline with six
units of potential. The endpoint is the first white tick after a run
of r black center observations. -/

namespace W51.SharpPairArithmetic

def budget (j : Nat) : Nat := (13*j+10)/2

theorem ready (r j k : Nat) (long : budget j≤r) (before : k<j) :
    (17*(k+1)+6)/2≤r+2*k := by
  unfold budget at long
  omega

theorem sufficient (P r : Nat) (proper : r<P) (enough : 13*P+72≤21*r) :
    budget ((P-r+3)/4)≤r := by
  unfold budget
  omega

theorem least_constant : ∃ P r, r<P ∧ 13*P+71≤21*r ∧
    ¬budget ((P-r+3)/4)≤r := by
  refine ⟨22,17,?_,?_,?_⟩ <;> decide +kernel

#print axioms budget
#print axioms ready
#print axioms sufficient
#print axioms least_constant
end W51.SharpPairArithmetic
