module
prelude
public import GeometricCeilingTail
public import ParameterizedPairGrid

@[expose] public section
namespace Erdos41.ParameterizedPriceCeiling
open ParameterizedPairGrid GeometricCeilingOffset FiniteOffsetDiagonals

private theorem fourth (a b : Nat) (ab : a≤b) : b^2-a^2=(b-a)*(b+a) := by
  let u := b-a
  have hb : a+u=b := by dsimp only [u]; omega
  have eqn : b^2=a^2+u*(b+a) := by rw [←hb]; grind
  rw [eqn,Nat.add_sub_cancel_left]

private theorem twelfth (a b : Nat) (ab : a≤b) : b^3-a^3=(b-a)*(b^2+a*b+a^2) := by
  let u := b-a
  have hb : a+u=b := by dsimp only [u]; omega
  have eqn : b^3=a^3+u*(b^2+a*b+a^2) := by rw [←hb]; grind
  rw [eqn,Nat.add_sub_cancel_left]

private theorem algebra (a b z D J U Q S : Nat) (ab : a≤b) (uv : 3*S^2≤8*D^2*Q^2)
    (endpoints : (b-a)*Q≤(b+a)*J*z) (lower : 8*J^2*(b^2-a^2)*(b^6-a^6)≤U) :
    9*(b^2-a^2)^4*S^2≤16*(D^2*z^2*U) := by
  let e := b^2-a^2
  let F := b^4+a^2*b^2+a^4
  have factor : e=(b-a)*(b+a) := fourth a b ab
  have factor3 : b^6-a^6=e*F := by
    have h := twelfth (a^2) (b^2) (Nat.pow_le_pow_left ab 2)
    change b^6-a^6=(b^2-a^2)*(b^4+a^2*b^2+a^4)
    simpa only [←Nat.pow_mul] using h
  have signal : 3*((b-a)*S)^2≤8*D^2*((b+a)*J*z)^2 := calc
    _ = (b-a)^2*(3*S^2) := by grind
    _ ≤ (b-a)^2*(8*D^2*Q^2) := Nat.mul_le_mul_left _ uv
    _ = (8*D^2)*((b-a)*Q)^2 := by grind
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left endpoints 2)
  have last : 3*(b+a)^4≤16*F := by
    dsimp only [F]
    simpa [Nat.mul_comm] using GeometricPriceCeiling.endpoint b a
  change 9*e^4*S^2≤_
  calc
    _ = (3*e^2*(b+a)^2)*(3*((b-a)*S)^2) := by rw [factor]; grind
    _ ≤ (3*e^2*(b+a)^2)*(8*D^2*((b+a)*J*z)^2) := Nat.mul_le_mul_left _ signal
    _ = (8*e^2*D^2*J^2*z^2)*(3*(b+a)^4) := by grind
    _ ≤ (8*e^2*D^2*J^2*z^2)*(16*F) := Nat.mul_le_mul_left _ last
    _ = (16*(D^2*z^2))*(8*J^2*e*(b^6-a^6)) := by rw [factor3]; grind
    _ ≤ (16*(D^2*z^2))*U := Nat.mul_le_mul_left _ lower
    _ = _ := by grind

/-- No finite parameter choice in the charged geometric rank/physical
grid can establish a normalized price of 16/9. -/
theorem ceiling (v : Data) : ¬normalized v 16 9 := by
  let A := v.A
  let B := v.B
  let J := v.J
  let D := v.D
  let E := v.E
  let a := B^2
  let b := A^2
  let Q := ((List.range (v.M+1)).map (fun d => J*(orientations d*weight A B E d))).sum
  have uv : 3*(signal v)^2≤8*D^2*Q^2 :=
    GeometricCeilingOffset.total A B J v.M E D v.shift v.coeff
      (Nat.lt_of_lt_of_le v.positive v.ordered) (fun d h => (v.exponents d h).1) v.disk v.safe
  have room : 2*v.M≤E := by have h := (v.exponents v.M (Nat.le_refl _)).1; dsimp only [E]; omega
  have tails : (b-a)*Q≤(b+a)*J*A^E := GeometricCeilingTail.bound A B E J v.M v.ordered room
  let delta := A^4-B^4
  let eta := A^12-B^12
  let U := (8*J*delta+16*A^4)*(J*eta+2*A^12)
  have lower : 8*J^2*delta*eta≤U := calc
    _ = (8*J*delta)*(J*eta) := by grind
    _ ≤ U := Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have both := algebra a b (A^E) D J U Q (signal v) (Nat.pow_le_pow_left v.ordered 2) uv tails
  have fourthA (x : Nat) : (x^2)^2=x^4 := by rw [←Nat.pow_mul]
  have sixthA (x : Nat) : (x^2)^6=x^12 := by rw [←Nat.pow_mul]
  dsimp only [a,b] at both
  rw [fourthA,fourthA,sixthA,sixthA] at both
  have result := both lower
  have power : (A^E)^2=A^(2*E) := by rw [←Nat.pow_mul,Nat.mul_comm E 2]
  rw [power] at result
  intro bad
  change 16*(D^2*A^(2*E)*(8*J*delta+16*A^4)*(J*eta+2*A^12))<9*(delta^4*(signal v)^2) at bad
  have align : 16*(D^2*A^(2*E)*U)<9*delta^4*(signal v)^2 := by
    simpa only [U,Nat.mul_assoc] using bad
  exact (Nat.not_lt_of_ge result) align

theorem no_two (v : Data) : ¬normalized v 2 1 := by
  intro bad
  apply ceiling v
  unfold normalized at *
  omega

end Erdos41.ParameterizedPriceCeiling
#print axioms Erdos41.ParameterizedPriceCeiling.ceiling
#print axioms Erdos41.ParameterizedPriceCeiling.no_two
