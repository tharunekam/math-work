
/- ===== Defs.lean ===== -/
import OMAStatements.S_mo_238755

/-!
Boundary-compatible adaptation of the rank-drop construction of Jin and Kazdan.
Definitions for the full MO238755 disproof. This file makes no completion claim.
-/

noncomputable section

namespace OMA.MO238755Counterexample

open MeasureTheory Metric
open scoped ContDiff

abbrev E3 := OMA.S_mo_238755.E 3

def mk3 (x y z : ℝ) : E3 := WithLp.toLp 2 ![x, y, z]

def phi (q : ℝ → ℝ) (z : ℝ) : ℝ := z + q (z ^ 2)

def shear (q : ℝ → ℝ) (p : E3) : E3 :=
  mk3 (p 0) (p 1) (p 0 * p 1 + p 2 + q (1 - (p 0) ^ 2 - (p 1) ^ 2))

def harmonicMap (φ : ℝ → ℝ) (p : E3) : E3 :=
  mk3 (p 0) (p 1) (p 0 * p 1 + φ (p 2))

def metricA (φ : ℝ → ℝ) (z : ℝ) : ℝ := -(deriv (deriv φ) z) / 2

def metric (φ : ℝ → ℝ) (i j : Fin 3) (p : E3) : ℝ :=
  let a := metricA φ (p 2)
  (!![1, -a, 0; -a, 1 + a ^ 2, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ) i j

def conductivity (φ : ℝ → ℝ) (p : E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  let a := metricA φ (p 2)
  !![1 + a ^ 2, a, 0; a, 1, 0; 0, 0, 1]

def jacobianDet (F : E3 → E3) (p : E3) : ℝ :=
  LinearMap.det ((fderiv ℝ F p : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3)

end OMA.MO238755Counterexample

/- ===== Profile.lean ===== -/

noncomputable section

namespace OMA.MO238755Counterexample

open scoped ContDiff

/-- Smoothly extend the negative square root from the required positive interval. -/
theorem exists_profile :
    ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧
      ∀ u ∈ Set.Ioo (1 / 16 : ℝ) (1 / 4 : ℝ), q u = -Real.sqrt u := by
  let rad : ℝ → ℝ := fun u =>
    1 / 32 + (u - 1 / 32) * Real.smoothTransition (32 * u - 1)
  have hs : ContDiff ℝ ∞ rad := by
    dsimp only [rad]
    fun_prop
  have hp (u : ℝ) : 0 < rad u := by
    dsimp only [rad]
    by_cases hu : u ≤ 1 / 32
    · rw [Real.smoothTransition.zero_of_nonpos (show 32 * u - 1 ≤ 0 by linarith)]
      norm_num
    · exact add_pos_of_pos_of_nonneg (by norm_num)
        (mul_nonneg (by linarith) (Real.smoothTransition.nonneg _))
  refine ⟨fun u => -Real.sqrt (rad u), (hs.sqrt (fun u => (hp u).ne')).neg, ?_⟩
  intro u hu
  have ha : 1 / 16 < u := hu.1
  have hr : rad u = u := by
    dsimp only [rad]
    rw [Real.smoothTransition.one_of_one_le (show 1 ≤ 32 * u - 1 by linarith)]
    ring
  change -Real.sqrt (rad u) = -Real.sqrt u
  rw [hr]

theorem contDiff_phi (q : ℝ → ℝ) (hq : ContDiff ℝ ∞ q) : ContDiff ℝ ∞ (phi q) := by
  unfold phi
  exact contDiff_id.add (hq.comp (contDiff_id.pow 2))

end OMA.MO238755Counterexample

/- ===== Metric.lean ===== -/

noncomputable section

namespace OMA.MO238755Counterexample

open OMA.S_mo_238755
open scoped ContDiff Matrix

private theorem smoothMetricA {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (metricA φ) := by
  have h₂ := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hφ).2).2
  exact h₂.neg.div_const 2

theorem metric_smooth {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (i j : Fin 3) :
    ContDiff ℝ ∞ (metric φ i j) := by
  have ha : ContDiff ℝ ∞ (fun p : E3 => metricA φ (p 2)) :=
    (smoothMetricA hφ).comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  fin_cases i <;> fin_cases j <;>
    first | exact contDiff_const | exact ha.neg | exact contDiff_const.add (ha.pow 2)

theorem metric_symmetric (φ : ℝ → ℝ) (i j : Fin 3) (p : E3) :
    metric φ i j p = metric φ j i p := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem metric_det (φ : ℝ → ℝ) (p : E3) : (metricMatrix (metric φ) p).det = 1 := by
  rw [Matrix.det_fin_three]
  simp [metricMatrix, metric]
  <;> ring

private theorem metric_inverse (φ : ℝ → ℝ) (p : E3) :
    (metricMatrix (metric φ) p)⁻¹ = conductivity φ p := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply,
      metricMatrix, metric, conductivity] <;> ring

theorem metric_posDef (φ : ℝ → ℝ) (p : E3) :
    (metricMatrix (metric φ) p).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · change (metricMatrix (metric φ) p).conjTranspose = _
    ext i j
    simpa [Matrix.conjTranspose_apply, metricMatrix] using metric_symmetric φ j i p
  · intro v hv
    let a := metricA φ (p 2)
    have heq : star v ⬝ᵥ ((metricMatrix (metric φ) p) *ᵥ v) =
        (v 0 - a * v 1)^2 + (v 1)^2 + (v 2)^2 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, metricMatrix, metric, a]
      <;> ring
    rw [heq]
    by_contra! hn
    have h₀ := sq_nonneg (v 0 - a * v 1)
    have h₁ := sq_nonneg (v 1)
    have h₂ := sq_nonneg (v 2)
    have e₁ : v 1 = 0 :=
      sq_eq_zero_iff.mp (show (v 1)^2 = 0 by linarith only [hn, h₀, h₁, h₂])
    have e₂ : v 2 = 0 :=
      sq_eq_zero_iff.mp (show (v 2)^2 = 0 by linarith only [hn, h₀, h₁, h₂])
    have ez : v 0 - a * v 1 = 0 :=
      sq_eq_zero_iff.mp (show (v 0 - a * v 1)^2 = 0 by linarith only [hn, h₀, h₁, h₂])
    have e₀ : v 0 = 0 := by simpa [e₁] using ez
    apply hv
    funext j
    fin_cases j <;> first | exact e₀ | exact e₁ | exact e₂

theorem harmonicMap_smooth {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (harmonicMap φ) := by
  apply (contDiff_piLp 2).mpr
  intro j
  fin_cases j
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  · change ContDiff ℝ ∞ (fun p : E3 => p 0 * p 1 + φ (p 2))
    exact (((contDiff_piLp_apply 2 (i := (0 : Fin 3))).mul
      (contDiff_piLp_apply 2 (i := (1 : Fin 3)))).add
      (hφ.comp (contDiff_piLp_apply 2 (i := (2 : Fin 3)))))

private theorem coord_diffAt (i : Fin 3) (p : E3) :
    DifferentiableAt ℝ (fun y : E3 => y i) p :=
  (PiLp.hasFDerivAt_apply 2 p i).differentiableAt

private theorem z_diffAt {c : ℝ → ℝ} (hc : Differentiable ℝ c) (p : E3) :
    DifferentiableAt ℝ (fun y : E3 => c (y 2)) p :=
  (hc (p 2)).comp p (coord_diffAt 2 p)

private theorem partial_coordinate (i j : Fin 3) (p : E3) :
    partialDeriv i (fun y : E3 => y j) p = if j = i then 1 else 0 := by
  change fderiv ℝ (EuclideanSpace.proj j : E3 →L[ℝ] ℝ) p (EuclideanSpace.single i 1) = _
  rw [ContinuousLinearMap.fderiv]
  exact EuclideanSpace.single_apply i 1 j

private theorem partial_z (i : Fin 3) (h : ℝ → ℝ) (hh : Differentiable ℝ h) (p : E3) :
    partialDeriv i (fun y : E3 => h (y 2)) p =
      deriv h (p 2) * (if (2 : Fin 3) = i then 1 else 0) := by
  let C : E3 →L[ℝ] ℝ := EuclideanSpace.proj 2
  have H : HasFDerivAt (fun y : E3 => h (y 2)) (deriv h (p 2) • C) p :=
    (hh (p 2)).hasDerivAt.comp_hasFDerivAt p C.hasFDerivAt
  rw [partialDeriv, H.fderiv]
  change deriv h (p 2) * (EuclideanSpace.single i 1) 2 = _
  rw [EuclideanSpace.single_apply]

private theorem partial_add (i : Fin 3) (u v : E3 → ℝ) (p : E3)
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
    partialDeriv i (fun y => u y + v y) p = partialDeriv i u p + partialDeriv i v p := by
  change (fderiv ℝ (u + v) p) _ = _
  rw [(hu.hasFDerivAt.add hv.hasFDerivAt).fderiv] <;> rfl

private theorem partial_mul (i : Fin 3) (u v : E3 → ℝ) (p : E3)
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
    partialDeriv i (fun y => u y * v y) p =
      u p * partialDeriv i v p + v p * partialDeriv i u p := by
  change (fderiv ℝ (u * v) p) _ = _
  rw [(hu.hasFDerivAt.mul hv.hasFDerivAt).fderiv] <;> rfl

private theorem partial_const (i : Fin 3) (r : ℝ) (p : E3) :
    partialDeriv i (fun _ : E3 => r) p = 0 := by
  simp [partialDeriv]

private theorem partial_xy (i : Fin 3) (p : E3) :
    partialDeriv i (fun y : E3 => y 0 * y 1) p =
      p 0 * (if (1 : Fin 3) = i then 1 else 0) +
      p 1 * (if (0 : Fin 3) = i then 1 else 0) := by
  rw [partial_mul i (fun y : E3 => y 0) (fun y : E3 => y 1) p (coord_diffAt 0 p) (coord_diffAt 1 p)]
  rw [partial_coordinate, partial_coordinate]

private def componentGradient (φ : ℝ → ℝ) (p : E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, 1, 0; p 1, p 0, deriv φ (p 2)]

private theorem partial_component {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (j k : Fin 3) (p : E3) :
    partialDeriv j (fun y => harmonicMap φ y k) p = componentGradient φ p k j := by
  have dφ := (contDiff_infty_iff_deriv.mp hφ).1
  fin_cases k
  · change partialDeriv j (fun y : E3 => y 0) p = _
    rw [partial_coordinate]
    fin_cases j <;> simp [componentGradient]
  · change partialDeriv j (fun y : E3 => y 1) p = _
    rw [partial_coordinate]
    fin_cases j <;> simp [componentGradient]
  · change partialDeriv j (fun y : E3 => y 0 * y 1 + φ (y 2)) p = _
    rw [partial_add j (fun y : E3 => y 0 * y 1) (fun y : E3 => φ (y 2)) p
      ((coord_diffAt 0 p).mul (coord_diffAt 1 p)) (z_diffAt dφ p)]
    rw [partial_xy, partial_z j φ dφ p]
    fin_cases j <;> simp [componentGradient]

private def fluxFormula (φ : ℝ → ℝ) (p : E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  let a := metricA φ (p 2)
  !![1 + a^2, a, 0; a, 1, 0; (1 + a^2) * p 1 + a * p 0, a * p 1 + p 0, deriv φ (p 2)]

private theorem flux_computation {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (k i : Fin 3) (p : E3) :
    Real.sqrt (metricMatrix (metric φ) p).det *
      (∑ j, (metricMatrix (metric φ) p)⁻¹ i j * partialDeriv j (fun y => harmonicMap φ y k) p) =
        fluxFormula φ p k i := by
  rw [metric_det, metric_inverse]
  simp only [Real.sqrt_one, one_mul, partial_component hφ]
  fin_cases i <;> fin_cases k <;>
    simp [conductivity, componentGradient, fluxFormula, Fin.sum_univ_three] <;> ring

private theorem partial_weight_coord (i j : Fin 3) (c : ℝ → ℝ) (hc : Differentiable ℝ c)
    (p : E3) :
    partialDeriv i (fun y : E3 => c (y 2) * y j) p =
      c (p 2) * (if j = i then 1 else 0) +
        p j * (deriv c (p 2) * (if (2 : Fin 3) = i then 1 else 0)) := by
  rw [partial_mul i (fun y : E3 => c (y 2)) (fun y : E3 => y j) p (z_diffAt hc p) (coord_diffAt j p),
    partial_coordinate, partial_z i c hc]

theorem harmonicMap_harmonic {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (p : E3) (k : Fin 3) :
    scaledLaplaceBeltrami (metric φ) (fun y => harmonicMap φ y k) p = 0 := by
  unfold scaledLaplaceBeltrami
  simp_rw [flux_computation hφ]
  rw [Fin.sum_univ_three]
  let a := metricA φ
  let b : ℝ → ℝ := fun z => 1 + (a z)^2
  have ha : Differentiable ℝ a := (contDiff_infty_iff_deriv.mp (smoothMetricA hφ)).1
  have hb : Differentiable ℝ b := (differentiable_const (1 : ℝ)).add (ha.pow 2)
  have hφ' : Differentiable ℝ (deriv φ) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hφ).2).1
  have h₂₀ : (2 : Fin 3) ≠ 0 := by decide
  have h₂₁ : (2 : Fin 3) ≠ 1 := by decide
  fin_cases k
  · change partialDeriv 0 (fun y : E3 => b (y 2)) p +
        partialDeriv 1 (fun y : E3 => a (y 2)) p + partialDeriv 2 (fun _ : E3 => 0) p = 0
    rw [partial_z 0 b hb, partial_z 1 a ha, partial_const]
    norm_num [h₂₀, h₂₁]
  · change partialDeriv 0 (fun y : E3 => a (y 2)) p +
        partialDeriv 1 (fun _ : E3 => 1) p + partialDeriv 2 (fun _ : E3 => 0) p = 0
    rw [partial_z 0 a ha, partial_const, partial_const]
    norm_num [h₂₀, h₂₁]
  · change partialDeriv 0 (fun y : E3 => b (y 2) * y 1 + a (y 2) * y 0) p +
        partialDeriv 1 (fun y : E3 => a (y 2) * y 1 + y 0) p +
        partialDeriv 2 (fun y : E3 => deriv φ (y 2)) p = 0
    rw [partial_add 0 (fun y : E3 => b (y 2) * y 1) (fun y : E3 => a (y 2) * y 0) p
         ((z_diffAt hb p).mul (coord_diffAt 1 p)) ((z_diffAt ha p).mul (coord_diffAt 0 p)),
       partial_add 1 (fun y : E3 => a (y 2) * y 1) (fun y : E3 => y 0) p
         ((z_diffAt ha p).mul (coord_diffAt 1 p)) (coord_diffAt 0 p),
       partial_weight_coord 0 1 b hb, partial_weight_coord 0 0 a ha,
       partial_weight_coord 1 1 a ha, partial_coordinate, partial_z 2 (deriv φ) hφ']
    norm_num [h₂₀, h₂₁, a, metricA] <;> ring

end OMA.MO238755Counterexample

/- ===== Geometry.lean ===== -/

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

/- ===== Main.lean ===== -/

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

#check OMA.MO238755Counterexample.exists_profile
#print axioms OMA.MO238755Counterexample.exists_profile

#check OMA.MO238755Counterexample.contDiff_phi
#print axioms OMA.MO238755Counterexample.contDiff_phi

#check OMA.MO238755Counterexample.metric_smooth
#print axioms OMA.MO238755Counterexample.metric_smooth

#check OMA.MO238755Counterexample.metric_symmetric
#print axioms OMA.MO238755Counterexample.metric_symmetric

#check OMA.MO238755Counterexample.metric_posDef
#print axioms OMA.MO238755Counterexample.metric_posDef

#check OMA.MO238755Counterexample.harmonicMap_smooth
#print axioms OMA.MO238755Counterexample.harmonicMap_smooth

#check OMA.MO238755Counterexample.harmonicMap_harmonic
#print axioms OMA.MO238755Counterexample.harmonicMap_harmonic

#check OMA.MO238755Counterexample.shear_smooth
#print axioms OMA.MO238755Counterexample.shear_smooth

#check OMA.MO238755Counterexample.boundary_agreement
#print axioms OMA.MO238755Counterexample.boundary_agreement

#check OMA.MO238755Counterexample.shear_jacobian
#print axioms OMA.MO238755Counterexample.shear_jacobian

#check OMA.MO238755Counterexample.slab_jacobian_zero
#print axioms OMA.MO238755Counterexample.slab_jacobian_zero

#check OMA.MO238755Counterexample.singular_volume_ne_zero
#print axioms OMA.MO238755Counterexample.singular_volume_ne_zero

#check OMA.MO238755Counterexample.full_disproof
#print axioms OMA.MO238755Counterexample.full_disproof

#check OMA.disproof
#print axioms OMA.disproof
