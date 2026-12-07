prelude
import Init.Omega
import Init.Data.Nat.Lemmas
import Init.Data.AC

namespace Erdos77Overlap

/-- Every point of the rectangle [0,C]^2 lies above the affine
minorant rb ≥ C(r+b)−C². The statement uses natural arithmetic. -/
theorem rectangle (r b C : Nat) (hr : r≤C) (hb : b≤C) :
    C*(r+b) ≤ C*C+r*b := by
  let x := C-r
  have split : r+x=C := by dsimp [x]; omega
  calc
    _ = r*C+(r+x)*b := by rw [split,Nat.mul_add,Nat.mul_comm C r]
    _ = r*C+x*b+r*b := by rw [Nat.add_mul]; omega
    _ ≤ r*C+x*C+r*b :=
      Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left x hb) _) _
    _ = (r+x)*C+r*b := by rw [Nat.add_mul]
    _ = _ := by rw [split]

/-- If r+b=n, both degrees are capped by qD, and their product by nD,
then (q−1)n≤q²D. -/
theorem improve (n D q r b : Nat) (positive : 0<D) (one : 1≤q)
    (sum : r+b=n) (hr : r≤q*D) (hb : b≤q*D) (mixed : r*b≤n*D) :
    (q-1)*n ≤ q*q*D := by
  have bound := rectangle r b (q*D) hr hb
  rw [sum] at bound
  have both := Nat.le_trans bound (Nat.add_le_add_left mixed (q*D*(q*D)))
  have lhs : q*D*n=(q*n)*D := by ac_rfl
  have rhs : q*D*(q*D)+n*D=(q*q*D+n)*D := by rw [Nat.add_mul]; ac_rfl
  rw [lhs,rhs] at both
  have cancel := Nat.le_of_mul_le_mul_right both positive
  have eq : (q-1)*n+n=q*n := by
    rw [←Nat.succ_mul,show (q-1).succ=q by omega]
  omega

/-- Passing from a critical graph of order R'-1 to the Ramsey ratio
also absorbs the two lost vertices. -/
theorem critical_ratio (R R' q : Nat) (base : 1≤R) (top : 2≤R') (hq : 2≤q)
    (bound : (q-1)*(R'-2) ≤ q*q*(R-1)) : (q-1)*R' ≤ q*q*R := by
  have room : (q-1)*2 ≤ q*q := Nat.mul_le_mul (by omega) hq
  calc
    _ = (q-1)*(R'-2)+(q-1)*2 := by rw [←Nat.mul_add,show R'-2+2=R' by omega]
    _ ≤ q*q*(R-1)+q*q := Nat.add_le_add bound room
    _ = _ := by rw [←Nat.mul_succ,show (R-1).succ=R by omega]

end Erdos77Overlap

#print axioms Erdos77Overlap.rectangle
#print axioms Erdos77Overlap.improve
#print axioms Erdos77Overlap.critical_ratio
