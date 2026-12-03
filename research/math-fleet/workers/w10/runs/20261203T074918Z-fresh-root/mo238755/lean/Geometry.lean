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
    rw [← geometry_coordinate_derivative hF, hx, (PiLp.hasFDerivAt_apply 2 p 0).fderiv] <;> rfl
  have secondRow (v : E3) : (fderiv ℝ F p v) 1 = v 1 := by
    rw [← geometry_coordinate_derivative hF, hy, (PiLp.hasFDerivAt_apply 2 p 1).fderiv] <;> rfl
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

theorem shear_jacobian {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q) (p : E3) :
    jacobianDet (shear q) p = 1 := by
  have hf := ((shear_smooth hq).differentiable (by simp)) p
  rw [geometry_det_last hf rfl rfl]
  have hg : DifferentiableAt ℝ (fun y => shear q y 2) p :=
    (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).differentiableAt.comp p hf
  have hd := geometry_vertical_derivative hg
  let c := p 0 * p 1 + p 2 + q (1 - (p 0)^2 - (p 1)^2)
  have hline : (fun r : ℝ => shear q (p + r • EuclideanSpace.single 2 1) 2) =
      (fun r => c + r) := by
    funext r
    simp [c, shear, mk3, EuclideanSpace.single, PiLp.single_apply] <;> ring
  rw [hline] at hd
  exact hd.unique ((hasDerivAt_id' (0 : ℝ)).const_add c)

private theorem geometry_zero_jacobian (p : E3) :
    jacobianDet (harmonicMap (fun _ => 0)) p = 0 := by
  have hc (i : Fin 3) : ContDiff ℝ ∞ (fun z : E3 => z i) := contDiff_piLp_apply 2
  have hs : ContDiff ℝ ∞ (harmonicMap (fun _ => 0)) := by
    apply (contDiff_piLp 2).2
    intro i
    fin_cases i
    · exact hc 0
    · exact hc 1
    · exact ((hc 0).mul (hc 1)).add contDiff_const
  have hf := (hs.differentiable (by simp)) p
  rw [geometry_det_last hf rfl rfl]
  have hg : DifferentiableAt ℝ (fun y => harmonicMap (fun _ => 0) y 2) p :=
    (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).differentiableAt.comp p hf
  have hd := geometry_vertical_derivative hg
  have hline : (fun r : ℝ => harmonicMap (fun _ => 0)
      (p + r • EuclideanSpace.single 2 1) 2) = (fun _ => p 0 * p 1) := by
    funext r
    simp [harmonicMap, mk3, EuclideanSpace.single, PiLp.single_apply]
  rw [hline] at hd
  exact hd.unique (hasDerivAt_const (0 : ℝ) (p 0 * p 1))

private theorem geometry_phi_zero {q : ℝ → ℝ}
    (hflat : ∀ u ∈ Ioo (1/16 : ℝ) (1/4), q u = -Real.sqrt u)
    {z : ℝ} (hz : z ∈ Ioo (1/4 : ℝ) (1/2)) : phi q z = 0 := by
  obtain ⟨hz₁, hz₂⟩ := hz
  have hsq : z^2 ∈ Ioo (1/16 : ℝ) (1/4) := by
    constructor
    · nlinarith [mul_pos (sub_pos.mpr hz₁) (show 0 < z + 1/4 by linarith)]
    · nlinarith [mul_pos (sub_pos.mpr hz₂) (show 0 < 1/2 + z by linarith)]
  rw [phi, hflat _ hsq, Real.sqrt_sq (by linarith : 0 ≤ z)]
  ring

theorem slab_jacobian_zero {q : ℝ → ℝ}
    (hflat : ∀ u ∈ Ioo (1/16 : ℝ) (1/4), q u = -Real.sqrt u)
    {p : E3} (hz : p 2 ∈ Ioo (1/4 : ℝ) (1/2)) :
    jacobianDet (harmonicMap (phi q)) p = 0 := by
  have hc : Continuous (fun z : E3 => z 2) :=
    (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).continuous
  have hn : ∀ᶠ z in 𝓝 p, z 2 ∈ Ioo (1/4 : ℝ) (1/2) :=
    (isOpen_Ioo.preimage hc).mem_nhds hz
  have he : harmonicMap (phi q) =ᶠ[𝓝 p] harmonicMap (fun _ => 0) := by
    filter_upwards [hn] with z hz'
    simp [harmonicMap, geometry_phi_zero hflat hz']
  unfold jacobianDet
  rw [he.fderiv_eq (𝕜 := ℝ)]
  exact geometry_zero_jacobian p

theorem singular_volume_ne_zero {q : ℝ → ℝ}
    (hflat : ∀ u ∈ Ioo (1/16 : ℝ) (1/4), q u = -Real.sqrt u) :
    volume {p : E3 | p ∈ ball (0 : E3) 1 ∧ jacobianDet (harmonicMap (phi q)) p = 0} ≠ 0 := by
  let c : E3 := EuclideanSpace.single 2 (3/8 : ℝ)
  have hnorm : ‖c‖ = 3/8 := by
    norm_num [c, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs]
  have hsub : ball c (1/16 : ℝ) ⊆
      {p : E3 | p ∈ ball (0 : E3) 1 ∧ jacobianDet (harmonicMap (phi q)) p = 0} := by
    intro p hp
    have hd : dist p c < 1/16 := hp
    have hball : p ∈ ball (0 : E3) 1 := by
      change dist p 0 < 1
      calc
        dist p 0 ≤ dist p c + dist c 0 := dist_triangle _ _ _
        _ < 1 := by rw [dist_zero_right, hnorm]; linarith
    have hc : c 2 = 3/8 := by simp [c, EuclideanSpace.single, PiLp.single_apply]
    have hh := (PiLp.dist_apply_le p c (2 : Fin 3)).trans_lt hd
    rw [hc, Real.dist_eq, abs_lt] at hh
    exact ⟨hball, slab_jacobian_zero hflat ⟨by linarith [hh.1], by linarith [hh.2]⟩⟩
  exact ((Metric.measure_ball_pos volume c (by norm_num : (0 : ℝ) < 1/16)).trans_le
    (measure_mono hsub)).ne'

end OMA.MO238755Counterexample
