prelude
import Init.Omega
import Init.Data.Nat.Lemmas
import Init.Data.AC

namespace Erdos77RatioSlack

/-- The defects of both color degrees from a common ceiling record the
exact excess above the boundary degree product. -/
theorem capped_product (c d b : Nat) (red : d≤c) (blue : b≤c) :
    c*(d+b)+(c-d)*(c-b)=c*c+d*b := by
  have hd : d+(c-d)=c := by omega
  have hb : b+(c-b)=c := by omega
  calc
    _ = (b+(c-b))*d+(d+(c-d))*b+(c-d)*(c-b) := by rw [hd,hb,Nat.mul_add]
    _ = (d+(c-d))*(b+(c-b))+d*b := by simp only [Nat.mul_add,Nat.add_mul]; ac_rfl
    _ = _ := by rw [hd,hb]

/-- Combine the exact mixed-row count with the two-sided degree budget.
This form avoids any truncated subtraction of the target ratio. -/
theorem exact_budget (n m D q Q P E : Nat) (one : 1≤q)
    (rows : Q+P=n*m*D)
    (localProducts : n*(q*D)*m+E=n*(q*D)*(q*D)+P) :
    Q+E+n*D*((q-1)*m)=n*D*(q*q*D) := by
  have split : 1+(q-1)=q := by omega
  have lhs : n*(q*D)*m=n*m*D+n*D*((q-1)*m) := by
    calc
      _ = n*((1+(q-1))*D)*m := by rw [split]
      _ = _ := by simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul]; ac_rfl
  have rhs : n*(q*D)*(q*D)=n*D*(q*q*D) := by ac_rfl
  rw [lhs,rhs] at localProducts
  omega

/-- A strict upper bound on the size of the low-deficit tail makes the
ratio budget strictly positive by an explicit amount. -/
theorem tail_forces_slack (n m D q Q E low K J : Nat) (many : J*low<n) (one : 1≤J)
    (tail : (n-low)*(K+1)≤Q)
    (budget : Q+E+n*D*((q-1)*m)=n*D*(q*q*D)) :
    (J-1)*(K+1)+J*D*((q-1)*m)<J*D*(q*q*D) := by
  have nl : low≤n := by
    have small : low≤J*low := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right low one
    omega
  have decomp : J*n=J*low+J*(n-low) := by rw [←Nat.mul_add,show low+(n-low)=n by omega]
  have copies : J*n=n+(J-1)*n := by
    calc
      _ = (1+(J-1))*n := by rw [show 1+(J-1)=J by omega]
      _ = _ := by rw [Nat.add_mul,Nat.one_mul]
  have counts : (J-1)*n<J*(n-low) := by omega
  have strict := Nat.mul_lt_mul_of_pos_right counts (show 0<K+1 by omega)
  have up := Nat.mul_le_mul_left J tail
  have scaled := congrArg (fun x : Nat => J*x) budget
  change J*(Q+E+n*D*((q-1)*m))=J*(n*D*(q*q*D)) at scaled
  rw [Nat.mul_add,Nat.mul_add] at scaled
  have order : n*((J-1)*(K+1))<J*Q := by
    calc
      _ = ((J-1)*n)*(K+1) := by ac_rfl
      _ < (J*(n-low))*(K+1) := strict
      _ = J*((n-low)*(K+1)) := by ac_rfl
      _ ≤ _ := up
  have active : n*((J-1)*(K+1)+J*D*((q-1)*m))<n*(J*D*(q*q*D)) := by
    rw [Nat.mul_add,show n*(J*D*((q-1)*m))=J*(n*D*((q-1)*m)) by ac_rfl,
      show n*(J*D*(q*q*D))=J*(n*D*(q*q*D)) by ac_rfl]
    omega
  exact Nat.lt_of_not_ge (fun opposite => (Nat.not_le_of_gt active) (Nat.mul_le_mul_left n opposite))

end Erdos77RatioSlack

#print axioms Erdos77RatioSlack.capped_product
#print axioms Erdos77RatioSlack.exact_budget
#print axioms Erdos77RatioSlack.tail_forces_slack
