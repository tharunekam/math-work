import Init

/-! Readiness arithmetic for a 169/20 moving-pair deadline and a
29-cell score in the interval from zero to 82. -/
namespace W51.RefinedPairArithmetic

def budget (j : Nat) : Nat := (129*j+122)/20

theorem ready (r j k : Nat) (long : budget j≤r) (before : k<j) :
    (169*(k+1)+82)/20≤r+2*k := by
  unfold budget at long
  omega

theorem sufficient (P r : Nat) (proper : r<P) (enough : 129*P+796≤209*r) :
    budget ((P-r+3)/4)≤r := by
  unfold budget
  omega

theorem least_constant : ∃ P r, r<P ∧ 129*P+795≤209*r ∧
    ¬budget ((P-r+3)/4)≤r := by
  refine ⟨23,18,?_,?_,?_⟩ <;> decide +kernel

#print axioms budget
#print axioms ready
#print axioms sufficient
#print axioms least_constant
end W51.RefinedPairArithmetic
