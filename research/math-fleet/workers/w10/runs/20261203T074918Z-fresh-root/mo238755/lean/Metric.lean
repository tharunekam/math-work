import Mo238755.Defs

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
