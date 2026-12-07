module
prelude
public import Init.Grind
public import Init.GrindInstances.Ring.Nat
public import Init.Omega
public import Init.Data.Nat.Power2

@[expose] public section
namespace Erdos41.GeometricShiftSignal

/-- Combine a proper integer angular direction, the previous-shift
inequality and the squared finite cell after clearing every denominator. -/
theorem lower (u v s t c r k m n P E : Nat) (positive : 0<c)
    (factor : (u^2+v^2)*c=v^6+u^6)
    (angle : 2*E^2*(u^2+v^2)≤P^2)
    (shift : r^2*t^2*v^6≤k^2*s^2*(v^6+u^6))
    (cell : c*m^2≤u^2*v^2*n^2) :
    2*E^2*(r*m*t*v^2)^2≤(s*u*P*k*n)^2 := by
  apply Nat.le_of_mul_le_mul_left _ positive
  calc
    c*(2*E^2*(r*m*t*v^2)^2) = (2*E^2*r^2*t^2*v^4)*(c*m^2) := by grind
    _ ≤ (2*E^2*r^2*t^2*v^4)*(u^2*v^2*n^2) := Nat.mul_le_mul_left _ cell
    _ = (2*E^2*u^2*n^2)*(r^2*t^2*v^6) := by grind
    _ ≤ (2*E^2*u^2*n^2)*(k^2*s^2*(v^6+u^6)) := Nat.mul_le_mul_left _ shift
    _ = (c*(s*u*k*n)^2)*(2*E^2*(u^2+v^2)) := by rw [←factor]; grind
    _ ≤ (c*(s*u*k*n)^2)*P^2 := Nat.mul_le_mul_left _ angle
    _ = c*(s*u*P*k*n)^2 := by grind

end Erdos41.GeometricShiftSignal
#print axioms Erdos41.GeometricShiftSignal.lower
