import Mo238755.Defs

noncomputable section

namespace OMA.MO238755Counterexample

open MeasureTheory Metric Set Filter
open scoped ContDiff Topology

theorem shear_smooth {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (shear q) := by
  have hc (i : Fin 3) : ContDiff ℝ ∞ (fun p : E3 => p i) := contDiff_piLp_apply 2
  apply (contDiff_piLp 2).2
  intro i
  fin_cases i
  · exact hc 0
  · exact hc 1
  · exact ((((hc 0).mul (hc 1)).add (hc 2)).add
      (hq.comp ((contDiff_const.sub ((hc 0).pow 2)).sub ((hc 1).pow 2))))

theorem boundary_agreement (q : ℝ → ℝ) {p : E3} (hp : p ∈ sphere (0 : E3) 1) :
    harmonicMap (phi q) p = shear q p := by
  have hn : ‖p‖ = 1 := by simpa [Metric.mem_sphere] using hp
  have hsq := EuclideanSpace.real_norm_sq_eq p
  rw [hn, Fin.sum_univ_three] at hsq
  have hz : 1 - (p 0)^2 - (p 1)^2 = (p 2)^2 := by nlinarith
  simp [harmonicMap, shear, phi, hz, add_assoc]

private theorem geometry_coordinate_derivative {F : E3 → E3} {p : E3}
    (hF : DifferentiableAt ℝ F p) (i : Fin 3) (v : E3) :
    fderiv ℝ (fun y => F y i) p v = (fderiv ℝ F p v) i := by
  exact congrArg (fun L : E3 →L[ℝ] ℝ => L v)
    ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt.comp p hF.hasFDerivAt).fderiv

private theorem geometry_det_last {F : E3 → E3} {p : E3}
    (hF : DifferentiableAt ℝ F p)
    (hx : (fun x => F x 0) = (fun x : E3 => x 0))
    (hy : (fun x => F x 1) = (fun x : E3 => x 1)) :
    jacobianDet F p = fderiv ℝ (fun x => F x 2) p (EuclideanSpace.single 2 1) := by
  have firstRow (v : E3) : (fderiv ℝ F p v) 0 = v 0 := by
    rw [← geometry_coordinate_derivative hF, hx, (PiLp.hasFDerivAt_apply 2 p 0).fderiv]
    rfl
  have secondRow (v : E3) : (fderiv ℝ F p v) 1 = v 1 := by
    rw [← geometry_coordinate_derivative hF, hy, (PiLp.hasFDerivAt_apply 2 p 1).fderiv]
    rfl
  rw [geometry_coordinate_derivative hF, jacobianDet,
    ← LinearMap.det_toMatrix (PiLp.basisFun 2 ℝ (Fin 3)), Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, firstRow, secondRow, PiLp.single_apply]

private theorem geometry_vertical_derivative {g : E3 → ℝ} {p : E3}
    (hg : DifferentiableAt ℝ g p) :
    HasDerivAt (fun r : ℝ => g (p + r • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
      (fderiv ℝ g p (EuclideanSpace.single 2 1)) 0 := by
  let v : E3 := EuclideanSpace.single 2 1
  have hline : HasDerivAt (fun r : ℝ => p + r • v) v 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p)
  have hg' : HasFDerivAt g (fderiv ℝ g p) (p + (0 : ℝ) • v) := by
    simpa using hg.hasFDerivAt
  exact hg'.comp_hasDerivAt 0 hline

end OMA.MO238755Counterexample
