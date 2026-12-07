import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1
import CubeDefs

open Set MeasureTheory NavierStokes
open scoped ContDiff

namespace W589

/-- The existing unrooted quadratic velocity estimate fails on small constant fields. -/
theorem old_sobolev_hypothesis_false :
    ¬ OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1.H1 := by
  rintro ⟨C,hC,h⟩
  let t : ℝ := (C+1)⁻¹
  have hp : 0 < C+1 := by linarith
  have ht : 0 < t := inv_pos.mpr hp
  have hCt : (C+1)*t = 1 := mul_inv_cancel₀ hp.ne'
  let u : Space := EuclideanSpace.single (0 : Fin 3) t
  have hu : ‖u‖ = t := by
    simp [u, EuclideanSpace.single, Real.norm_of_nonneg ht.le]
  have zero_mem : (0 : Space) ∈ cube := by
    intro i
    change (0 : ℝ) ∈ Icc 0 1
    exact ⟨le_rfl,zero_le_one⟩
  have hbad := h (fun _ : Space => u) contDiff_const (fun _ _ => rfl) (0 : Space) zero_mem
  change ‖u‖ ≤ C * ∫ z in cube,
    ‖u‖ ^ 2 + ‖fderiv ℝ (fun _ : Space => u) z‖ ^ 2 +
      ‖iteratedFDeriv ℝ 2 (fun _ : Space => u) z‖ ^ 2 at hbad
  have h2 : iteratedFDeriv ℝ 2 (fun _ : Space => u) = 0 :=
    iteratedFDeriv_const_of_ne (by decide) u
  have bound : t ≤ C*t^2 := by
    simpa [hu, fderiv_const, h2, setIntegral_const, measureReal_def, cube_volume] using hbad
  have small : C*t < 1 := by linarith
  nlinarith [mul_lt_mul_of_pos_right small ht]

end W589

#print axioms W589.old_sobolev_hypothesis_false
