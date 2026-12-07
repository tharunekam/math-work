import RayBound
import CubeAverage
import CubeHolder

namespace W589
open Set MeasureTheory
open scoped ContDiff
noncomputable section

/-- Explicit cube estimate in dimension three, with strictly subquadratic
    integrability of the Hessian.  Periodicity is unnecessary on the cube. -/
theorem cube_sobolev {w : Space → Space} (hw : ContDiff ℝ ∞ w) {y : Space} (hy : y ∈ cube) :
    ‖w y‖ ≤ (∫ z in cube, ‖w z‖ + Real.sqrt 3 * ‖fderiv ℝ w z‖) +
      15 * (∫ z in cube, ‖iteratedFDeriv ℝ 2 w z‖ ^ (5/3:ℝ)) ^ (3/5:ℝ) := by
  let g := fun x : Space => ‖iteratedFDeriv ℝ 2 w x‖
  let K := (∫ z in cube, (g z) ^ (5/3:ℝ)) ^ (3/5:ℝ)
  let L := fun z : Space => ‖w z‖ + Real.sqrt 3 * ‖fderiv ℝ w z‖
  let R := fun z : Space => ∫ t : ℝ in 0..1, t*g (y+t • (z-y))
  have hg : Continuous g := ((contDiff_infty.1 hw 2).continuous_iteratedFDeriv').norm
  obtain ⟨hRi,hRK⟩ := average_homothetic_rays hg y K
    (fun t ht => cube_homothety_holder hg (fun _ => norm_nonneg _) hy ht)
  have hL : Continuous L := hw.continuous.norm.add
    (continuous_const.mul (hw.continuous_fderiv (by simp)).norm)
  have hLi : IntegrableOn L cube := hL.continuousOn.integrableOn_compact cube_compact
  have h3Ri : IntegrableOn (fun z => 3*R z) cube := hRi.const_mul 3
  have hconst : IntegrableOn (fun _ : Space => ‖w y‖) cube :=
    continuous_const.continuousOn.integrableOn_compact cube_compact
  have hpt : ∀ z ∈ cube, ‖w y‖ ≤ L z + 3*R z := fun z hz => cube_ray_bound hw hy hz
  have h := setIntegral_mono_on hconst (hLi.add h3Ri) cube_compact.measurableSet hpt
  have hc : (∫ _z in cube, ‖w y‖) = ‖w y‖ := by
    rw [MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def, cube_volume, ENNReal.toReal_one, one_smul]
  rw [hc] at h
  change ‖w y‖ ≤ ∫ z in cube, (L z + 3*R z) at h
  rw [integral_add hLi h3Ri, integral_const_mul] at h
  change ‖w y‖ ≤ (∫ z in cube, L z) + 15*K
  change (∫ z in cube, R z) ≤ 5*K at hRK
  linarith

end
end W589
