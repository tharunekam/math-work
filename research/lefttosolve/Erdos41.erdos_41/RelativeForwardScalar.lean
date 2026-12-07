module
prelude
public import Init.Omega
public import Init.Data.Nat.Lemmas

@[expose] public section
namespace Erdos41.RelativeForwardScalar

/-- A cubic lower gap count transfers an absolute derivative deficit to an arbitrarily
strong relative derivative deficit at the same anchor. -/
theorem relative (a R g d C K M : Nat) (ap : 0<a) (floor : a^2≤C*g^3)
    (scale : K^3*C≤M^3) (dip : M^3*a*d^3<R^3) :
    K*a*d<R*g := by
  have gp : 0<g := by
    cases g with
    | zero =>
      have p : 0<a^2 := Nat.pow_pos ap
      simp only [Nat.zero_pow (by decide : 0 < 3),Nat.mul_zero] at floor
      omega
    | succ n => exact Nat.succ_pos _
  have raw : (K*a*d)^3 < (R*g)^3 := calc
    _ = K^3*a^2*(a*d^3) := by
      rw [Nat.mul_pow,Nat.mul_pow,show a^3=a^2*a from Nat.pow_succ _ _]
      simp only [Nat.mul_assoc]
    _ ≤ K^3*(C*g^3)*(a*d^3) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ floor)
    _ = (K^3*C)*(a*d^3)*g^3 := by simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
    _ ≤ M^3*(a*d^3)*g^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ scale)
    _ = (M^3*a*d^3)*g^3 := by rw [Nat.mul_assoc (M^3) a (d^3)]
    _ < R^3*g^3 := Nat.mul_lt_mul_of_pos_right dip (Nat.pow_pos gp)
    _ = _ := (Nat.mul_pow _ _ _).symm
  exact (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp raw

end Erdos41.RelativeForwardScalar
#print axioms Erdos41.RelativeForwardScalar.relative
