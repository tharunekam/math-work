prelude
import Init.Omega
import Init.Data.Nat.Lemmas
import Init.Data.AC

namespace Erdos77Saturated

/-- For a fixed sum and an interval containing both factors, the product
takes its smaller value at an endpoint. -/
theorem rectangle_lower (lo hi d b : Nat) (total : d+b=lo+hi) (left : lo≤d) (right : d≤hi) :
    lo*hi ≤ d*b := by
  let x := d-lo
  let y := hi-d
  have hx : lo+x=d := by dsimp [x]; omega
  have hy : d+y=hi := by dsimp [y]; omega
  have hb : lo+y=b := by omega
  have exactSum : lo*hi+x*y=d*b := by
    rw [←hy,←hx,←hb]
    simp only [Nat.mul_add,Nat.add_mul]
    rw [Nat.mul_comm x lo]
    ac_rfl
  omega

/-- In the more numerous color of a graph with its anchored mixed cap, m>8D and m≥300
force density at least 17/20 even with denominator m+1. -/
theorem dense_color (m d b D : Nat) (size : 300≤m) (degrees : d+b=m)
    (major : b≤d) (anchored : d*b≤m*D) (eight : 8*D<m) : 17*(m+1)≤20*d := by
  apply Nat.le_of_not_gt
  intro fail
  have hi : 1000*d≤853*m := by omega
  have lo : 147*m≤1000*d := by omega
  have totals : 1000*d+1000*b=147*m+853*m := by omega
  have corner := rectangle_lower (147*m) (853*m) (1000*d) (1000*b) totals lo hi
  have a : (147*m)*(853*m)=125391*(m*m) := by
    change _=(147*853)*(m*m)
    ac_rfl
  have c : (1000*d)*(1000*b)=1000000*(d*b) := by
    change _=(1000*1000)*(d*b)
    ac_rfl
  rw [a,c] at corner
  have below : 8*(d*b)<m*m := by
    calc
      _ ≤ 8*(m*D) := Nat.mul_le_mul_left 8 anchored
      _ = (8*D)*m := by ac_rfl
      _ < _ := Nat.mul_lt_mul_of_pos_right eight (by omega)
  have scaled := Nat.mul_lt_mul_of_pos_left below (by decide : 0<125000)
  rw [←Nat.mul_assoc] at scaled
  change 1000000*(d*b)<125000*(m*m) at scaled
  omega

end Erdos77Saturated

#print axioms Erdos77Saturated.rectangle_lower
#print axioms Erdos77Saturated.dense_color
