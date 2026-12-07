import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Erdos132.CircleRadiusGrowth

/-- The comparison count requires only one test size: four times an
integer upper bound for 1+R/m. The cubic overlap estimate then bounds m
by an explicit fifteenth power. -/
theorem growth (m s R I H : ℕ) (many : 3≤m) (positive : 0<H)
    (density : R+m≤H*m)
    (overlap : I^3≤(100000:ℕ)^3*H^12*m^2)
    (incidences : ∀t : ℕ,0<t → t≤s → t*m≤2*R+6*t^2*I+4) :
    s<4*H ∨ m≤(4800000:ℕ)^3*H^15 := by
  by_cases few : s<4*H
  · exact Or.inl few
  right
  have sample := incidences (4*H) (by omega) (by omega)
  have main : H*m≤48*H^2*I := by nlinarith only [sample,density,many]
  have bounded : m≤48*H*I := by
    apply Nat.le_of_mul_le_mul_left (c:=H) _ positive
    nlinarith only [main]
  have cube := Nat.pow_le_pow_left bounded 3
  have transfer := Nat.mul_le_mul_left ((48*H)^3) overlap
  have mpos : 0<m := by omega
  apply Nat.le_of_mul_le_mul_left (c:=m^2) _ (by positivity)
  calc
    m^2*m=m^3 := by ring
    _≤(48*H*I)^3 := cube
    _=(48*H)^3*I^3 := by ring
    _≤(48*H)^3*((100000:ℕ)^3*H^12*m^2) := transfer
    _=m^2*((4800000:ℕ)^3*H^15) := by ring

end Erdos132.CircleRadiusGrowth
#print axioms Erdos132.CircleRadiusGrowth.growth
