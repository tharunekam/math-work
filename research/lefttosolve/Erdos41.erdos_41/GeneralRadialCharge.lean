module
prelude
public import Init.Grind
public import Init.GrindInstances.Ring.Nat
public import Init.Omega
public import Init.Data.Nat.Div.Lemmas
public import Init.Data.Nat.Power2

@[expose] public section
namespace Erdos41.GeneralRadialCharge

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
theorem bound (u v w h D E K : Nat) (positive : 0<w) (kp : 0<K) (dp : 2≤D)
    (scaler : K*E^2≤(D-2)^2*(K-1))
    (cap : (u^2+v^2)*h^2≤2*w^2)
    (radial : 2*(K-1)*w^2≤K*((u^2+v^2)*h^2))
    (loss : (u+v)*w≤2*((u^2+v^2)*h)) :
    let x := D*u*h/w
    let y := D*v*h/w
    x^2+y^2≤2*D^2 ∧ 2*E^2*(u^2+v^2)≤(x*u+y*v)^2 := by
  let x := D*u*h/w
  let y := D*v*h/w
  let s := u^2+v^2
  let p := x*u+y*v
  obtain ⟨xu,xl⟩ := quotient (D*u*h) w positive
  obtain ⟨yu,yl⟩ := quotient (D*v*h) w positive
  change x*w≤D*u*h at xu
  change y*w≤D*v*h at yu
  change D*u*h≤(x+1)*w at xl
  change D*v*h≤(y+1)*w at yl
  change s*h^2≤2*w^2 at cap
  change 2*(K-1)*w^2≤K*(s*h^2) at radial
  change (u+v)*w≤2*(s*h) at loss
  change x^2+y^2≤2*D^2 ∧ 2*E^2*s≤p^2
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (show 0<w^2 from Nat.pow_pos positive)
    calc
      w^2*(x^2+y^2) = (x*w)^2+(y*w)^2 := by grind
      _ ≤ (D*u*h)^2+(D*v*h)^2 := Nat.add_le_add
        (Nat.pow_le_pow_left xu 2) (Nat.pow_le_pow_left yu 2)
      _ = D^2*(s*h^2) := by dsimp only [s]; grind
      _ ≤ D^2*(2*w^2) := Nat.mul_le_mul_left _ cap
      _ = w^2*(2*D^2) := by grind
  · have raw : D*(s*h)≤p*w+(u+v)*w := calc
      D*(s*h) = (D*u*h)*u+(D*v*h)*v := by dsimp only [s]; grind
      _ ≤ ((x+1)*w)*u+((y+1)*w)*v :=
        Nat.add_le_add (Nat.mul_le_mul_right _ xl) (Nat.mul_le_mul_right _ yl)
      _ = p*w+(u+v)*w := by dsimp only [p]; grind
    have factor : (D-2)*(s*h)+2*(s*h)=D*(s*h) := by
      rw [←Nat.add_mul,Nat.sub_add_cancel dp]
    have amplitude : (D-2)*(s*h)≤p*w := by omega
    have scalePos : 0<K*w^2 := Nat.mul_pos kp (Nat.pow_pos positive)
    apply Nat.le_of_mul_le_mul_left _ scalePos
    calc
      (K*w^2)*(2*E^2*s) = (K*E^2)*(2*s*w^2) := by grind
      _ ≤ ((D-2)^2*(K-1))*(2*s*w^2) := Nat.mul_le_mul_right _ scaler
      _ = ((D-2)^2*s)*(2*(K-1)*w^2) := by grind
      _ ≤ ((D-2)^2*s)*(K*(s*h^2)) := Nat.mul_le_mul_left _ radial
      _ = K*((D-2)*(s*h))^2 := by grind
      _ ≤ K*(p*w)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left amplitude 2)
      _ = (K*w^2)*p^2 := by grind

end Erdos41.GeneralRadialCharge
#print axioms Erdos41.GeneralRadialCharge.bound
