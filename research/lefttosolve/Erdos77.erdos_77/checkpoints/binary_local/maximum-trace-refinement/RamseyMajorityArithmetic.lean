prelude
import Init.Omega
import Init.Data.Nat.Lemmas
import Init.Data.AC

namespace Erdos77Overlap

/-- At least half of a row's imbalance is represented by marked columns.
If each marked column charges that imbalance against the mixed cap, then
the ambient order is at most four times the cap. -/
theorem majority_deficit (m r b D x : Nat) (pos : 0<m) (total : r+b=m) (low : r≤b)
    (many : b-r≤2*x) (charged : 2*(r*b)+x*(b-r)≤2*(m*D)) : m≤4*D := by
  let a := b-r
  have bridge : r+a=b := by dsimp [a]; omega
  have order : r+(r+a)=m := by omega
  have square : m*m=4*(r*b)+a*a := by
    rw [←order,←bridge]
    simp only [Nat.mul_add,Nat.add_mul]
    rw [Nat.mul_comm a r]
    omega
  have gain : a*a≤(2*x)*a := Nat.mul_le_mul_right _ many
  rw [Nat.mul_assoc] at gain
  have available := Nat.mul_le_mul_left 2 charged
  rw [Nat.mul_add,←Nat.mul_assoc 2 2,←Nat.mul_assoc 2 2] at available
  change 4*(r*b)+2*(x*a)≤4*(m*D) at available
  have full := Nat.le_trans (Nat.add_le_add_left gain (4*(r*b))) available
  rw [←square, show 4*(m*D)=4*D*m by ac_rfl] at full
  exact Nat.le_of_mul_le_mul_right full pos

end Erdos77Overlap

#print axioms Erdos77Overlap.majority_deficit
