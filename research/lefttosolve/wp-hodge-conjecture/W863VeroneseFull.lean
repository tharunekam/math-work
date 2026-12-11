import W863Veronese
import W863VeroneseSmooth

/-! The standard affine charts of projective space in the registered projector
model. A nonzero diagonal entry selects a representative with that coordinate
equal to one; the other coordinates are recovered by taking entry ratios in
the corresponding column. This includes the one-point space in dimension zero. -/
namespace W863Veronese

open OMA.S_wp_hodge_conjecture W863LinearPlanes W863FlagGeometry
open W863SegreAffine W863SegreChartCover W863SegreCalculus

variable {n : ℕ}

noncomputable def chartRead (i : Fin (n+1)) (M : HSpace n) : HChartSpace n :=
  fun j => M (i.succAbove j,i) / M (i,i)

theorem chartRead_fill (i : Fin (n+1)) (u : HChartSpace n) :
    chartRead i (projPt (fill i u)) = u := by
  funext j
  exact (normalized_ratio (fill i u) i (i.succAbove j) (fill_same i u)).trans (fill_other i u j)

theorem differentiable_fill (i : Fin (n+1)) : Differentiable ℂ (fill i) := by
  apply differentiable_pi.mpr
  intro r
  by_cases hr : r = i
  · subst r
    simp only [fill_same]
    fun_prop
  · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hr
    simpa only [fill_other] using
      (differentiable_apply (𝕜 := ℂ) j : Differentiable ℂ (fun u : HChartSpace n => u j))

theorem differentiableAt_chartRead (i : Fin (n+1)) (M : HSpace n) (hi : M (i,i) ≠ 0) :
    DifferentiableAt ℝ (chartRead i) M := by
  apply differentiableAt_pi.mpr
  intro j
  have numerator : DifferentiableAt ℝ (fun T : HSpace n => T (i.succAbove j,i)) M :=
    differentiableAt_apply _ M
  have denominator : DifferentiableAt ℝ (fun T : HSpace n => T (i,i)) M :=
    differentiableAt_apply _ M
  have pair : DifferentiableAt ℝ (fun T : HSpace n => (T (i.succAbove j,i), T (i,i))) M := by
    fun_prop
  have ratio : DifferentiableAt ℂ (fun z : ℂ × ℂ => z.1 / z.2)
      (M (i.succAbove j,i), M (i,i)) := by
    have h₁ : DifferentiableAt ℂ (fun z : ℂ × ℂ => z.1) (M (i.succAbove j,i), M (i,i)) := by fun_prop
    have h₂ : DifferentiableAt ℂ (fun z : ℂ × ℂ => z.2) (M (i.succAbove j,i), M (i,i)) := by fun_prop
    simpa only [div_eq_mul_inv] using h₁.fun_mul (h₂.fun_inv hi)
  exact (ratio.restrictScalars ℝ).comp M pair

theorem injective_fill_fderiv (i : Fin (n+1)) (u : HChartSpace n) :
    Function.Injective (fderiv ℝ (fun v => projPt (fill i v)) u) := by
  let F := fun v => projPt (fill i v)
  have hi : F u (i,i) ≠ 0 :=
    (diagonal_projPt_iff _ (fill_ne_zero i u) i).mpr (fun h => one_ne_zero ((fill_same i u).symm.trans h))
  have hf : DifferentiableAt ℝ F u :=
    (W863SegreDifferential.differentiableAt_projector _ (fill_ne_zero i u)).comp u
      ((differentiable_fill i u).restrictScalars ℝ)
  have inv : chartRead i ∘ F = id := funext (chartRead_fill i)
  have deriv := fderiv_comp u (differentiableAt_chartRead i (F u) hi) hf
  rw [inv, fderiv_id] at deriv
  have undo (v : HChartSpace n) : fderiv ℝ (chartRead i) (F u) (fderiv ℝ F u v) = v :=
    (congrArg (fun l : HChartSpace n →L[ℝ] HChartSpace n => l v) deriv).symm
  intro a b hab
  exact (undo a).symm.trans ((congrArg (fun w => fderiv ℝ (chartRead i) (F u) w) hab).trans (undo b))

theorem full_chart_image (i : Fin (n+1)) :
    (fun u : HChartSpace n => projPt (fill i u)) '' Set.univ =
      Full n ∩ {M | M (i,i) ≠ 0} := by
  ext M
  constructor
  · rintro ⟨u,_,rfl⟩
    refine ⟨⟨fill i u,by trivial,fill_ne_zero i u,rfl⟩, ?_⟩
    exact (diagonal_projPt_iff _ (fill_ne_zero i u) i).mpr
      (fun h => one_ne_zero ((fill_same i u).symm.trans h))
  · rintro ⟨⟨z,_,hz,rfl⟩,hi⟩
    exact ⟨coords i z,Set.mem_univ _,projPt_fill_coords i z ((diagonal_projPt_iff z hz i).mp hi)⟩

/-- Full complex projective n-space is smooth of registered complex dimension n. -/
theorem smoothProj_full (n : ℕ) : SmoothProj n n (Full n) := by
  refine ⟨projAlg_projectivize ⊤, (W863SegreConnected.isPathConnected_full n).isConnected, ?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := W863PlanePresentation.exists_chart ⊤ (⟨x,hx⟩ : Full n)
  refine ⟨Set.univ, {M | M (i,i) ≠ 0}, fill i, chartRead i, ?_,
    isOpen_ne_fun (continuous_apply _) continuous_const, hi, full_chart_image i, ?_,
    fun u _ => chartRead_fill i u, fun u _ => injective_fill_fderiv i u⟩
  · exact ⟨isOpen_univ, (differentiable_fill i).differentiableOn,
      fun u _ => ⟨fill_ne_zero i u, fill i u, by trivial, fill_ne_zero i u, rfl⟩⟩
  · exact fun M hM => (differentiableAt_chartRead i M hM.2).continuousAt.continuousWithinAt

/-- The ordered quadratic Veronese image is smooth of complex dimension n. -/
theorem smoothProj_variety (n : ℕ) : SmoothProj (dim n n) n (variety n) :=
  smoothProj_image (smoothProj_full n)

end W863Veronese
