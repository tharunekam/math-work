module
prelude
public import Init.Grind
public import Init.GrindInstances.Ring.Nat
public import Init.Omega
public import Init.Data.Nat.Div.Lemmas
public import Init.Data.Nat.Power2

@[expose] public section
namespace Erdos41.IntegerRadialCharge

private theorem quotient (z w : Nat) (positive : 0<w) :
    z/w*w≤z ∧ z≤(z/w+1)*w := by
  constructor
  · exact Nat.div_mul_le_self z w
  · have e := Nat.mod_add_div z w
    have r := Nat.mod_lt z positive
    rw [Nat.mul_comm w (z/w)] at e
    rw [Nat.add_mul,Nat.one_mul]
    omega

/-- Angular signal and disk cap survive single-coordinate floor errors on
a common integral denominator. All bounds are squared natural inequalities. -/
theorem bound (u v w h : Nat) (positive : 0<w)
    (cap : (u^2+v^2)*h^2≤2*w^2)
    (radial : 2*9978^2*w^2≤10000^2*((u^2+v^2)*h^2))
    (loss : (u+v)*w≤2*((u^2+v^2)*h)) :
    let x := 10000*u*h/w
    let y := 10000*v*h/w
    x^2+y^2≤2*10000^2 ∧ 2*9976^2*(u^2+v^2)≤(x*u+y*v)^2 := by
  let x := 10000*u*h/w
  let y := 10000*v*h/w
  let s := u^2+v^2
  let p := x*u+y*v
  obtain ⟨xu,xl⟩ := quotient (10000*u*h) w positive
  obtain ⟨yu,yl⟩ := quotient (10000*v*h) w positive
  change x*w≤10000*u*h at xu
  change y*w≤10000*v*h at yu
  change 10000*u*h≤(x+1)*w at xl
  change 10000*v*h≤(y+1)*w at yl
  change s*h^2≤2*w^2 at cap
  change 2*9978^2*w^2≤10000^2*(s*h^2) at radial
  change (u+v)*w≤2*(s*h) at loss
  change x^2+y^2≤2*10000^2 ∧ 2*9976^2*s≤p^2
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (show 0<w^2 from Nat.pow_pos positive)
    calc
      w^2*(x^2+y^2) = (x*w)^2+(y*w)^2 := by grind
      _ ≤ (10000*u*h)^2+(10000*v*h)^2 := Nat.add_le_add
        (Nat.pow_le_pow_left xu 2) (Nat.pow_le_pow_left yu 2)
      _ = 10000^2*(s*h^2) := by dsimp only [s]; grind
      _ ≤ 10000^2*(2*w^2) := Nat.mul_le_mul_left _ cap
      _ = w^2*(2*10000^2) := by grind
  · have raw : 10000*(s*h)≤p*w+(u+v)*w := calc
      10000*(s*h) = (10000*u*h)*u+(10000*v*h)*v := by dsimp only [s]; grind
      _ ≤ ((x+1)*w)*u+((y+1)*w)*v :=
        Nat.add_le_add (Nat.mul_le_mul_right _ xl) (Nat.mul_le_mul_right _ yl)
      _ = p*w+(u+v)*w := by dsimp only [p]; grind
    have amplitude : 9998*(s*h)≤p*w := by omega
    have scaler : 10000^2*9976^2≤9998^2*9978^2 := by decide
    have scalePos : 0<10000^2*w^2 := Nat.mul_pos (by decide) (Nat.pow_pos positive)
    apply Nat.le_of_mul_le_mul_left _ scalePos
    calc
      (10000^2*w^2)*(2*9976^2*s) = (10000^2*9976^2)*(2*s*w^2) := by grind
      _ ≤ (9998^2*9978^2)*(2*s*w^2) := Nat.mul_le_mul_right _ scaler
      _ = (9998^2*s)*(2*9978^2*w^2) := by grind
      _ ≤ (9998^2*s)*(10000^2*(s*h^2)) := Nat.mul_le_mul_left _ radial
      _ = 10000^2*(9998*(s*h))^2 := by grind
      _ ≤ 10000^2*(p*w)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left amplitude 2)
      _ = (10000^2*w^2)*p^2 := by grind

end Erdos41.IntegerRadialCharge
#print axioms Erdos41.IntegerRadialCharge.bound
