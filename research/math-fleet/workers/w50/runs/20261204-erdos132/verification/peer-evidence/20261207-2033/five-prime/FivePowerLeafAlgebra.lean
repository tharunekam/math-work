import Mathlib.Tactic.Ring

namespace Erdos132.FivePowerLeafAlgebra

variable {K : Type*} [CommRing K] [IsDomain K]

theorem one_offset {p P v V h : K} (hp : p = h * V) (hv : v = h * P) :
    p * P = v * V := by
  calc
    p * P = (h * P) * V := by rw [hp]; ring
    _ = v * V := by rw [hv]

theorem two_offsets {p P q Q h radiusSq : K} (ne : p ≠ q)
    (hp : p = h * q) (hQ : Q = h * P)
    (hcenter : radiusSq + p * Q = h * (radiusSq + P * q)) :
    p * P = radiusSq ∧ q * Q = radiusSq := by
  have same : p * P = q * Q := by rw [hp, hQ]; ring
  have product : (q - p) * (radiusSq - p * P) = 0 := by
    calc
      (q - p) * (radiusSq - p * P) =
          (radiusSq * q + p * (p * P)) - p * (radiusSq + P * q) := by ring
      _ = (radiusSq * q + p * (q * Q)) - p * (radiusSq + P * q) := by rw [same]
      _ = q * (radiusSq + p * Q) - p * (radiusSq + P * q) := by ring
      _ = 0 := by rw [hcenter, hp]; ring
  have h := (mul_eq_zero.mp product).resolve_left (sub_ne_zero.mpr ne.symm)
  have first : p * P = radiusSq := (sub_eq_zero.mp h).symm
  exact ⟨first, same.symm.trans first⟩

theorem fixed_coefficient {r R : K} (unit : r * R = 1)
    (coefficient : 2 + r = r * (2 + R)) : r = 1 := by
  calc
    r = (r * (2 + R) - r) - r * R := by ring
    _ = ((2 + r) - r) - 1 := by rw [← coefficient, unit]
    _ = 1 := by ring

end Erdos132.FivePowerLeafAlgebra

#print axioms Erdos132.FivePowerLeafAlgebra.one_offset
#print axioms Erdos132.FivePowerLeafAlgebra.two_offsets
#print axioms Erdos132.FivePowerLeafAlgebra.fixed_coefficient
