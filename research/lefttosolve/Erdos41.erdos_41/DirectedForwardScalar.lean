module
prelude
public import RelativeForwardScalar
public import Init.GrindInstances.Ring.Nat
public import Init.Data.Int.OfNat
public import Init.Data.Int.Linear
public import Init.Grind.Ring.CommSolver
public import Init.Grind.Ring.CommSemiringAdapter
public import Init.Grind.Order

@[expose] public section
namespace Erdos41.DirectedForwardScalar

/-- If the relative gap-count slope is below one eighth, the normalized cubic gap
profile loses at least the fraction R/(4a) from a to a+R. -/
theorem drop (a R g d : Nat) (hi : R≤a) (rp : 0<R) (gp : 0<g)
    (slope : 8*a*d<R*g) :
    4*a*(g+d)^3*a^2 < (4*a-R)*g^3*(a+R)^2 := by
  let v := a-R
  have split : a=R+v := by dsimp [v]; omega
  have trim : 4*a-R=3*R+4*v := by omega
  have id : 512*(4*a-R)*(a+R)^2 =
      4*(8*a+R)^3 + 4*R*(807*R^2+1640*R*v+704*v^2) := by
    rw [trim,split]
    grind only
  have R2pos : 0<R^2 := Nat.pow_pos rp
  have extra : 0<4*R*(807*R^2+1640*R*v+704*v^2) := Nat.mul_pos
    (Nat.mul_pos (by decide) rp) (by omega)
  have poly : 4*(8*a+R)^3<512*(4*a-R)*(a+R)^2 := by omega
  have first : 8*a*(g+d)≤(8*a+R)*g := by
    rw [Nat.mul_add,Nat.add_mul]
    omega
  have cube := Nat.pow_le_pow_left first 3
  have bound := Nat.mul_le_mul_left 4 cube
  have strict := Nat.mul_lt_mul_of_pos_right poly (Nat.pow_pos (n:=3) gp)
  have norm : 4*((8*a+R)*g)^3=4*(8*a+R)^3*g^3 := by grind only
  rw [norm] at bound
  have result := Nat.lt_of_le_of_lt bound strict
  have lhs : 4*(8*a*(g+d))^3 = 512*(4*a*(g+d)^3*a^2) := by grind only
  have rhs : 512*(4*a-R)*(a+R)^2*g^3=512*((4*a-R)*g^3*(a+R)^2) := by grind only
  rw [lhs,rhs] at result
  apply Nat.lt_of_not_ge
  intro bad
  exact (Nat.not_lt_of_ge (Nat.mul_le_mul_left 512 bad)) result

end Erdos41.DirectedForwardScalar
#print axioms Erdos41.DirectedForwardScalar.drop
