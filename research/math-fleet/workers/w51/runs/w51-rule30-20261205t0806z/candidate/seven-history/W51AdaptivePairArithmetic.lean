import Init

/-! Readiness arithmetic for a 93/11 moving-pair deadline and a
29-cell score in the interval from zero to 45. -/
namespace W51.AdaptivePairArithmetic

def budget (j : Nat) : Nat := (71*j+67)/11

theorem ready (r j k : Nat) (long : budget j≤r) (before : k<j) :
    (93*(k+1)+45)/11≤r+2*k := by
  unfold budget at long
  omega

theorem sufficient (P r : Nat) (proper : r<P) (enough : 71*P+438≤115*r) :
    budget ((P-r+3)/4)≤r := by
  unfold budget
  omega

theorem least_constant : ∃ P r, r<P ∧ 71*P+437≤115*r ∧
    ¬budget ((P-r+3)/4)≤r := by
  refine ⟨23,18,?_,?_,?_⟩ <;> decide +kernel

#print axioms budget
#print axioms ready
#print axioms sufficient
#print axioms least_constant
end W51.AdaptivePairArithmetic
