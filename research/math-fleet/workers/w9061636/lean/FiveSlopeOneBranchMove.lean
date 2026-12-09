import Mathlib

namespace BealCM.FiveFibre.SlopeOne

variable {R : Type*} [CommRing R] [CharP R 5]

/-- An explicit Bezout certificate for the reduced residual quartic and
its derivative, uniform over every characteristic-five coefficient ring. -/
theorem quartic_bezout (t : R) :
    (2 * t ^ 2 - t - 2) * (t ^ 4 - t - 1) +
      (2 * t ^ 3 - t ^ 2 - 2 * t + 1) * (4 * t ^ 3 - 1) = 1 := by
  have h5 : (5 : R) = 0 := CharP.cast_eq_zero R 5
  calc
    _ = 1 + 5 * (t - 2 * t ^ 4 - t ^ 5 + 2 * t ^ 6) := by ring
    _ = 1 := by rw [h5]; ring

/-- The fixed slope-one line gives the same residual quartic at each of
the five branch sections. -/
theorem norm_at_branch (u t : R) (hu : u ^ 5 - u = 0) :
    (u + t) ^ 5 - (u + t) - t ^ 2 = t * (t ^ 4 - t - 1) := by
  have h5 : (5 : R) = 0 := CharP.cast_eq_zero R 5
  calc
    _ = t * (t ^ 4 - t - 1) + (u ^ 5 - u) +
      5 * (u ^ 4 * t + 2 * u ^ 3 * t ^ 2 + 2 * u ^ 2 * t ^ 3 + u * t ^ 4) := by ring
    _ = _ := by rw [hu, h5]; ring

theorem quartic_root_simple [Nontrivial R] (t : R) (ht : t ^ 4 - t - 1 = 0) :
    t ≠ 0 ∧ IsUnit (4 * t ^ 3 - 1) := by
  have cert := quartic_bezout t
  rw [ht, mul_zero, zero_add] at cert
  refine ⟨?_, isUnit_iff_exists_inv'.mpr ⟨_, cert⟩⟩
  intro h
  simp [h] at ht

/-- Every reduced root of the full graph norm is simple. Each of its
four nondistinguished roots has nonzero ordinate on the fixed line. -/
theorem graph_norm_root_simple {K : Type*} [Field K] [CharP K 5]
    (t : K) (ht : t * (t ^ 4 - t - 1) = 0) :
    -2 * t - 1 ≠ 0 := by
  rcases mul_eq_zero.mp ht with hzero | hq
  · simp [hzero]
  · obtain ⟨ht0, hd⟩ := quartic_root_simple t hq
    have hp : t * (4 * t ^ 3 - 1) = -2 * t - 1 := by
      have h5 : (5 : K) = 0 := CharP.cast_eq_zero K 5
      linear_combination 4 * hq + (t + 1) * h5
    rw [← hp]
    exact mul_ne_zero ht0 hd.ne_zero

#print axioms quartic_bezout
#print axioms norm_at_branch
#print axioms quartic_root_simple
#print axioms graph_norm_root_simple
end BealCM.FiveFibre.SlopeOne
