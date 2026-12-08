import Mathlib

namespace Erdos132.NineteenProjection

theorem collision {K : Type*} [Field K] {y z c : K} (hy : y ≠ 0) (hz : z ≠ 0)
    (hne : y ≠ z) (h : y + c / y = z + c / z) : y * z = c := by
  have prod : (y - z) * (y * z - c) = 0 := by
    calc
      (y - z) * (y * z - c) = (y + c/y - (z + c/z)) * (y*z) := by
        field_simp [hy, hz] <;> ring
      _ = 0 := by rw [h, sub_self, zero_mul]
  exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr hne))

theorem scalar_absorption {K : Type*} [Field K] (d u q κ : K)
    (h : q * κ = q⁻¹) :
    q * (d ^ 4 * u + κ * d * u⁻¹) =
      d ^ 4 * (q * u) + d * (q * u)⁻¹ := by
  calc
    _ = d ^ 4 * (q * u) + (q * κ) * d * u⁻¹ := by ring
    _ = _ := by rw [h, mul_inv_rev]; ring

theorem norm_difference {K : Type*} [CommRing K] (x y a b : K) :
    (x + a) * (y + b) - x * y = y * a + x * b + a * b := by ring

theorem split_nineteen : 18 ^ 2 + 1 + 8 * 19 < 24 * (19 + 1) := by decide

#print axioms collision
#print axioms scalar_absorption
#print axioms norm_difference
#print axioms split_nineteen
end Erdos132.NineteenProjection
