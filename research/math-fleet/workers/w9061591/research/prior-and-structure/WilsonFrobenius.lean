import WilsonPartitionLower
import WilsonMatrixNorm

namespace W9061591.WilsonGeometry
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonFreeEnergy
open scoped Matrix Matrix.Norms.Frobenius

theorem frobenius_action {g : GaugeGroup} (a : g.image) :
    ‖a.val.val-1‖^2 = 2*((g.n+1:ℕ):ℝ)*action a := by
  let A := a.val.val
  let D : ℝ := ((g.n+1 : ℕ):ℝ)
  have hu : A * Aᴴ = 1 := a.val.property.2
  have hh : (A-1)*(A-1)ᴴ = (1-A)-(Aᴴ-1) := by
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,sub_mul,mul_sub,hu,mul_one,one_mul]
  have hr := congrArg Complex.re (frobenius_norm_sq_eq_trace (A-1))
  have ht : (1 : Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ).trace.re = D := by simp [D]
  change ‖A-1‖^2 = 2*D*(1-A.trace.re/D)
  have hD : D ≠ 0 := by dsimp [D]; positivity
  rw [hh,Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_conjTranspose] at hr
  simp only [← Complex.ofReal_pow,Complex.ofReal_re,Complex.sub_re,ht] at hr
  change ‖A - 1‖ ^ 2 = D - A.trace.re - (A.trace.re - D) at hr
  rw [hr]
  field_simp [hD]
  <;> ring

theorem entry_sq_le_action {g : GaugeGroup} (a : g.image) (i j : Fin (g.n+1)) :
    ‖(a.val.val-1) i j‖^2 ≤ 2*((g.n+1:ℕ):ℝ)*action a := by
  rw [← frobenius_action]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le_frobenius_norm _ i j) 2

end W9061591.WilsonGeometry
