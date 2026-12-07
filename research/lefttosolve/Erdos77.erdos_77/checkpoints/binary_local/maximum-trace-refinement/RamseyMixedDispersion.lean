prelude
import Init.Data.Nat.Basic
import Init.Data.AC

namespace Erdos77Dispersion

/-- If the two degrees differ by t, write the smaller pair weight as a
and the deficit of the larger mixed count as b. The opposed weights are
a and a+2t, and the opposed deficits are b+t and b. -/
theorem paired_deficit (a t b : Nat) :
    a*(b+t)+(a+2*t)*b = t*a + 2*(a+t)*b := by
  simp only [Nat.two_mul,Nat.mul_add,Nat.add_mul]
  rw [Nat.mul_comm t a]
  ac_rfl

/-- For t=x+1 and N-t=y+1, the degree-dispersion term t(N-t)
exceeds N-1 by exactly xy. -/
theorem separated_pair_excess (x y : Nat) :
    (x+1)*(y+1) = (x+y+1)+x*y := by
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
  ac_rfl

/-- A nontrivial cut of cardinalities x+1 and y+1 has at least N-1
crossing pairs, with N=x+y+2. -/
theorem nontrivial_cut (x y : Nat) : x+y+1 ≤ (x+1)*(y+1) := by
  rw [separated_pair_excess]
  exact Nat.le_add_right _ _

/-- If every degree-crossing pair costs at least N-1, one nontrivial
degree-class cut contributes at least (N-1)^2. -/
theorem cut_total_cost (x y : Nat) :
    (x+y+1)*(x+y+1) ≤ ((x+1)*(y+1))*(x+y+1) :=
  Nat.mul_le_mul_right _ (nontrivial_cut x y)

end Erdos77Dispersion

#print axioms Erdos77Dispersion.paired_deficit
#print axioms Erdos77Dispersion.separated_pair_excess
#print axioms Erdos77Dispersion.nontrivial_cut
#print axioms Erdos77Dispersion.cut_total_cost
