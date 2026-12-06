import Init

/-! Readiness arithmetic for a 1291/152 moving-pair deadline and a
29-cell score in the interval from zero to 527. -/
namespace W51.StrictPairArithmetic

def budget (j : Nat) : Nat := (987*j+831)/152

theorem ready (r j k : Nat) (long : budget j≤r) (before : k<j) :
    (1291*(k+1)+527)/152≤r+2*k := by
  unfold budget at long
  omega

theorem sufficient (P r : Nat) (proper : r<P) (enough : 987*P+5678≤1595*r) :
    budget ((P-r+3)/4)≤r := by
  unfold budget
  omega

theorem least_constant : ∃ P r, r<P ∧ 987*P+5677≤1595*r ∧
    ¬budget ((P-r+3)/4)≤r := by
  refine ⟨1544,959,?_,?_,?_⟩ <;> decide +kernel

#print axioms budget
#print axioms ready
#print axioms sufficient
#print axioms least_constant
end W51.StrictPairArithmetic
