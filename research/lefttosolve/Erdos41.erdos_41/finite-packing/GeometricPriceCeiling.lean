module
prelude
public import Init.Grind
public import Init.GrindInstances.Ring.Nat
public import Init.Data.Int.OfNat
public import Init.Omega
public import Init.Data.Nat.Div.Lemmas
public import Init.Data.Nat.Power2

@[expose] public section
namespace Erdos41.GeometricPriceCeiling

private theorem squared_difference (x y : Nat) : 2*(x*y)≤x^2+y^2 := by
  rcases Nat.le_total x y with xy|yx
  · let d := y-x
    have yd : x+d=y := by dsimp only [d]; omega
    rw [←yd]
    grind
  · let d := x-y
    have xd : y+d=x := by dsimp only [d]; omega
    rw [←xd]
    grind

theorem cauchy (x y u v : Nat) : (x*u+y*v)^2≤(x^2+y^2)*(u^2+v^2) := by
  have sq := squared_difference (x*v) (y*u)
  calc
    _ = (x*u)^2+(y*v)^2+2*((x*v)*(y*u)) := by grind
    _ ≤ (x*u)^2+(y*v)^2+((x*v)^2+(y*u)^2) := Nat.add_le_add_left sq _
    _ = _ := by grind

/-- Polynomial endpoint for the exact angular kernel. -/
theorem angle (u v : Nat) : 3*(u^2+v^2)*v^4≤4*(v^6+u^6) := by
  have sq := squared_difference (2*u^2) (v^2)
  have scaled := Nat.mul_le_mul_left (u^2+v^2) sq
  calc
    _ ≤ 4*(v^6+u^6) := by
      have balance : 4*(v^6+u^6)+(u^2+v^2)*(2*((2*u^2)*v^2)) =
          3*(u^2+v^2)*v^4+(u^2+v^2)*((2*u^2)^2+(v^2)^2) := by grind
      omega

/-- Every safe physical shift and every feasible integral angular
direction satisfy the same ratio upper bound. -/
theorem offset (x y u v s t D : Nat) (vp : 0<v)
    (disk : x^2+y^2≤2*D^2) (safe : s^2*(v^6+u^6)≤t^2*v^6) :
    3*(s*(x*u+y*v))^2≤8*D^2*(t*v)^2 := by
  have c := Nat.le_trans (cauchy x y u v) (Nat.mul_le_mul_right _ disk)
  have vpos : 0<v^4 := Nat.pow_pos vp
  apply Nat.le_of_mul_le_mul_left _ vpos
  calc
    _ = (3*s^2*v^4)*(x*u+y*v)^2 := by grind
    _ ≤ (3*s^2*v^4)*(2*D^2*(u^2+v^2)) := Nat.mul_le_mul_left _ c
    _ = (2*D^2*s^2)*(3*(u^2+v^2)*v^4) := by grind
    _ ≤ (2*D^2*s^2)*(4*(v^6+u^6)) := Nat.mul_le_mul_left _ (angle u v)
    _ = (8*D^2)*(s^2*(v^6+u^6)) := by grind
    _ ≤ (8*D^2)*(t^2*v^6) := Nat.mul_le_mul_left _ safe
    _ = _ := by grind

theorem endpoint (a b : Nat) : 3*(a+b)^4≤16*(a^4+a^2*b^2+b^4) := by
  let z := 13*a^2+14*a*b+13*b^2
  have sq := Nat.mul_le_mul_left z (squared_difference a b)
  have balance : 16*(a^4+a^2*b^2+b^4)+z*(2*(a*b)) =
      3*(a+b)^4+z*(a^2+b^2) := by dsimp only [z]; grind
  omega

end Erdos41.GeometricPriceCeiling
#print axioms Erdos41.GeometricPriceCeiling.cauchy
#print axioms Erdos41.GeometricPriceCeiling.angle
#print axioms Erdos41.GeometricPriceCeiling.offset
#print axioms Erdos41.GeometricPriceCeiling.endpoint
