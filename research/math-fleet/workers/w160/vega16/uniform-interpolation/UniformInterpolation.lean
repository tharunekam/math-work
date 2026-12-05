import Mathlib

open scoped BigOperators

namespace W160UniformInterpolation

/-- A bound at the endpoint and mixed coefficient controls the shorter segments. -/
theorem interpolate_interval (A C T U r z : ℝ)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hA : A ≤ U) (hC : C ≤ U)
    (hend : (1-r)^2*A + 2*r*(1-r)*C + r^2*T ≤ U) :
    (1-z*r)^2*A + 2*(z*r)*(1-z*r)*C + (z*r)^2*T ≤ U := by
  have hr0 : 0 ≤ 1-r := sub_nonneg.mpr hr'
  have hz0 : 0 ≤ 1-z := sub_nonneg.mpr hz'
  have hmid : (1-r)*A+r*C ≤ U := by
    calc
      _ ≤ (1-r)*U+r*U := add_le_add (mul_le_mul_of_nonneg_left hA hr0)
        (mul_le_mul_of_nonneg_left hC hr)
      _ = U := by ring
  have hm : 0 ≤ 2*z*(1-z) := by positivity
  calc
    _ = (1-z)^2*A + 2*z*(1-z)*((1-r)*A+r*C)
          + z^2*((1-r)^2*A + 2*r*(1-r)*C + r^2*T) := by ring
    _ ≤ (1-z)^2*U+2*z*(1-z)*U+z^2*U := by
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hA (sq_nonneg _))
        (mul_le_mul_of_nonneg_left hmid hm)) (mul_le_mul_of_nonneg_left hend (sq_nonneg _))
    _ = U := by ring

/-- Polarization bound for an arbitrary convex combination of capacity vertices. -/
theorem convex_pair_bound {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (P : ι → ι → ℝ) (U : ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hP : ∀ i j, P i j ≤ U) :
    (∑ i, ∑ j, w i * w j * P i j) ≤ U := by
  calc
    _ ≤ ∑ i, ∑ j, w i * w j * U := Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hP i j) (mul_nonneg (hw i) (hw j))
    _ = (∑ i, w i) * (∑ j, w j) * U := by
      simp only [Finset.sum_mul, Finset.mul_sum]
    _ = U := by rw [hs]; ring

end W160UniformInterpolation
