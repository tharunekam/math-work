import Mo238755.Profile
import Mo238755.Metric
import Mo238755.Geometry

noncomputable section

namespace OMA.MO238755Counterexample

open MeasureTheory Metric
open scoped ContDiff

/-- The full registered statement fails for a smooth three-dimensional metric. -/
theorem full_disproof : ¬ (type_of% @OMA.S_mo_238755.main) := by
  intro claimed
  obtain ⟨q, hq, hflat⟩ := exists_profile
  have hφ : ContDiff ℝ ∞ (phi q) := contDiff_phi q hq
  have hw : ContDiff ℝ ∞ (harmonicMap (phi q)) := harmonicMap_smooth hφ
  have hw₂ : ContDiff ℝ 2 (harmonicMap (phi q)) := (contDiff_infty.mp hw) 2
  have hfdet : ∀ p ∈ closedBall (0 : E3) 1,
      0 < LinearMap.det ((fderiv ℝ (shear q) p : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) := by
    intro p _
    change 0 < jacobianDet (shear q) p
    rw [shear_jacobian hq p]
    norm_num
  have hz := claimed 3 (metric (phi q)) (shear q) (harmonicMap (phi q))
    (metric_smooth hφ) (metric_symmetric (phi q))
    (fun p _ => metric_posDef (phi q) p)
    (shear_smooth hq) hfdet hw.continuous.continuousOn hw₂.contDiffOn
    (fun p _ k => harmonicMap_harmonic hφ p k)
    (fun p hp => boundary_agreement q hp)
  exact singular_volume_ne_zero hflat hz

end OMA.MO238755Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_238755.main) :=
  OMA.MO238755Counterexample.full_disproof
