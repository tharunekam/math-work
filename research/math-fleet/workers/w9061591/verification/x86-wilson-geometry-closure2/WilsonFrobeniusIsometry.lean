import WilsonFrobenius

/-! Right multiplication by a unitary preserves the Hilbert–Schmidt norm.
Extracted from WilsonFrobeniusCells so holonomy estimates can reuse the
matrix identity independently of the quantitative cell-counting argument. -/

namespace W9061591.WilsonGeometry
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open scoped Matrix Matrix.Norms.Frobenius

theorem frobenius_right_invariant {g : GaugeGroup} (a : g.image)
    (X : Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) : ‖X*a.val.val‖ = ‖X‖ := by
  let A := a.val.val
  have hu : A*Aᴴ = 1 := a.val.property.2
  have ht : ((X*A)*(X*A)ᴴ).trace = (X*Xᴴ).trace := by
    rw [Matrix.conjTranspose_mul,mul_assoc X A (Aᴴ*Xᴴ),← mul_assoc A Aᴴ Xᴴ,hu,one_mul]
  have h := WilsonGeometry.frobenius_norm_sq_eq_trace (X*A)
  rw [ht,← WilsonGeometry.frobenius_norm_sq_eq_trace X] at h
  have hh : ‖X*A‖^2 = ‖X‖^2 := by exact_mod_cast h
  change ‖X*A‖ = ‖X‖
  nlinarith [norm_nonneg (X*A),norm_nonneg X]

end W9061591.WilsonGeometry
