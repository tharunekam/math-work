module
prelude
public import Init.Grind
public import Init.GrindInstances.Ring.Nat
public import Init.Omega
public import Init.Data.Nat.Mod
public import Init.Data.Nat.Power2

@[expose] public section
namespace Erdos41.GeometricNormalizedSeparation

/-- Drop the common cell denominator after summing the squared angular
bound and applying the finite integral estimate. -/
theorem angular (C K Y S V F T W : Nat) (tp : 0<T)
    (weighted : C*(K*W)^2≤(Y*T*S)^2) (endpoint : F*T≤V*W) :
    C*(K*F)^2≤(Y*V*S)^2 := by
  have lower := Nat.pow_le_pow_left endpoint 2
  have upper := Nat.mul_le_mul_left (V^2) weighted
  have tpos : 0<T^2 := Nat.pow_pos tp
  apply Nat.le_of_mul_le_mul_left _ tpos
  calc
    T^2*(C*(K*F)^2) = (C*K^2)*(F*T)^2 := by grind
    _ ≤ (C*K^2)*(V*W)^2 := Nat.mul_le_mul_left _ lower
    _ = V^2*(C*(K*W)^2) := by grind
    _ ≤ V^2*(Y*T*S)^2 := upper
    _ = T^2*(Y*V*S)^2 := by grind

/-- A short scalar comparison implies the literal large-grid inequality.
Only a common positive integral scale is canceled. -/
theorem normalized (p q C R V F X Y cost power S : Nat)
    (pp : 0<power)
    (angularBound : C*(X*power*F)^2≤(Y*V*S)^2)
    (arithmetic : p*cost*(Y*V)^2<q*R*(C*(X*F)^2)) :
    p*(cost*power^2)<q*(R*S^2) := by
  have ppos : 0<power^2 := Nat.pow_pos pp
  have step := Nat.mul_lt_mul_of_pos_left arithmetic ppos
  have win := Nat.mul_le_mul_left (q*R) angularBound
  apply Nat.lt_of_mul_lt_mul_left
  calc
    (Y*V)^2*(p*(cost*power^2)) = power^2*(p*cost*(Y*V)^2) := by grind
    _ < power^2*(q*R*(C*(X*F)^2)) := step
    _ = q*R*(C*(X*power*F)^2) := by grind
    _ ≤ q*R*(Y*V*S)^2 := win
    _ = (Y*V)^2*(q*(R*S^2)) := by grind

end Erdos41.GeometricNormalizedSeparation
#print axioms Erdos41.GeometricNormalizedSeparation.angular
#print axioms Erdos41.GeometricNormalizedSeparation.normalized
