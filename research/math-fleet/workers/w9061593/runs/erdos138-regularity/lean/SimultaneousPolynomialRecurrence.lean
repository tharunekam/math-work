import CubicInverseCore

namespace E138Regularity.Higher

/-- Subtract the integral lattice correction in the primitive dual
direction; its remaining normal coordinate is the one rational residual. -/
theorem primitive_normal_residual {V : Type*} [AddCommGroup V] [Module ℝ V]
    (normal : V →ₗ[ℝ] ℝ) (u v : V) (primitive : normal v = 1)
    (degree : ℕ) (q m : ℝ) :
    normal ((q^(degree+1)) • u - (q^degree*m) • v) =
      q^degree * (q * normal u - m) := by
  simp only [map_sub, map_smul, smul_eq_mul, primitive, mul_one, pow_succ]
  ring

/-- Lifting an orthogonal-projection approximation costs at most its
controlled normal residual, independently of the dimension. -/
theorem lattice_projection_lift_error {E : Type*} [SeminormedAddCommGroup E]
    (u v z : E) (error bound : ℝ) (normal : ‖u-v‖ ≤ error)
    (lower : ‖v-z‖ ≤ bound) : ‖u-z‖ ≤ error+bound := by
  calc
    _ = ‖(u-v)+(v-z)‖ := by congr 1; abel
    _ ≤ ‖u-v‖+‖v-z‖ := norm_add_le _ _
    _ ≤ _ := add_le_add normal lower

/-- The index of a nonprimitive short dual vector is bounded using the
integral lower-dimensional covolume. -/
theorem primitive_multiple_bound (h D small radius : ℝ)
    (hh : 0 ≤ h) (hD : 0 ≤ D) (unit : 1 ≤ D*small)
    (short : h*small ≤ radius) : h ≤ D*radius := by
  have a := mul_le_mul_of_nonneg_left unit hh
  have b := mul_le_mul_of_nonneg_left short hD
  nlinarith

end E138Regularity.Higher
