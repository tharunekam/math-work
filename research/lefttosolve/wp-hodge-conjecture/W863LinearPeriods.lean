import W863SmoothFacePeriod
import W863Periods
import W863ChartTransport
import W863PrismSupport
import W863FormCoordinates

/-! For a real continuous linear map of the registered ambient spaces,
pulling a form back and pushing a smooth rational singular chain forward
give identical periods. The identity allows arbitrary collisions among the
pushed simplices and also covers degree zero. -/

namespace W863LinearPeriods

open OMA.S_wp_hodge_conjecture W863ChartTransport W863Periods W863SimplexInterior
open W863CoordinateExterior W863SmoothFacePeriod MeasureTheory
open scoped ContDiff

variable {m n j : ℕ}

private noncomputable def continuousMap (L : HSpace m →L[ℝ] HSpace n) : C(HSpace m,HSpace n) :=
  ⟨L, L.continuous⟩

noncomputable def pull (L : HSpace m →L[ℝ] HSpace n) (form : AmbientForm (HSpace n) j) :
    AmbientForm (HSpace m) j :=
  fun x => (form (L x)).compContinuousLinearMap L

theorem smooth_pull (L : HSpace m →L[ℝ] HSpace n) (form : AmbientForm (HSpace n) j)
    {r : ℕ∞ω} (hω : ContDiff ℝ r form) : ContDiff ℝ r (pull L form) := by
  have he : W863FormCoordinates.pull L form = pull L form := by
    funext x
    simp only [W863FormCoordinates.pull, pull, L.fderiv]
  rw [← he]
  exact W863FormCoordinates.contDiff_pull L form hω L.contDiff (by
    rw [show (fderiv ℝ (L : HSpace m → HSpace n)) = (fun _ : HSpace m => L) from
      funext fun y => L.fderiv]
    exact contDiff_const)

theorem exterior_pull (L : HSpace m →L[ℝ] HSpace n) (form : AmbientForm (HSpace n) j)
    (x : HSpace m) (hω : DifferentiableAt ℝ form (L x)) :
    extDeriv (pull L form) x = (extDeriv form (L x)).compContinuousLinearMap L := by
  have smooth : ContDiffAt ℝ (minSmoothness ℝ 2) L x := L.contDiff.contDiffAt
  change extDeriv (fun y => (form (L y)).compContinuousLinearMap L) x = _
  simpa only [L.fderiv] using (extDeriv_pullback hω smooth le_rfl)

theorem smooth_simplex (L : HSpace m →L[ℝ] HSpace n)
    (s : Simplex j (HSpace m)) (hs : IsSmoothSimplex s) :
    IsSmoothSimplex ((continuousMap L).comp s) := by
  obtain ⟨g, hg, agree⟩ := hs
  exact ⟨L ∘ g, fun r => L.contDiff.comp (hg r), fun t => congrArg L (agree t)⟩

theorem simplex_period (L : HSpace m →L[ℝ] HSpace n) (form : AmbientForm (HSpace n) j)
    (s : Simplex j (HSpace m)) (hs : IsSmoothSimplex s) :
    simplexPeriod form ((continuousMap L).comp s) = simplexPeriod (pull L form) s := by
  obtain ⟨g, hg, agree⟩ := hs
  have old : IsSmoothSimplex s := ⟨g, hg, agree⟩
  rw [eval_extension form _ (smooth_simplex L s old) (L ∘ g) (fun t => congrArg L (agree t)),
    eval_extension (pull L form) s old g agree]
  apply setIntegral_congr_fun (W863SimplexSlice.closed_domain j).measurableSet
  intro x _
  have dg := (hg 1).differentiable one_ne_zero x
  change form (L (g x)) (fun i => fderiv ℝ (L ∘ g) x (axis i)) =
    pull L form (g x) (fun i => fderiv ℝ g x (axis i))
  rw [fderiv_comp x L.differentiableAt dg, L.fderiv]
  rfl

theorem period_push (L : HSpace m →L[ℝ] HSpace n) (form : AmbientForm (HSpace n) j)
    (c : Chain j (HSpace m)) (hc : IsSmoothChain c) :
    period form (push j (continuousMap L) c) = period (pull L form) c := by
  rw [← periodFunctional_apply, ← periodFunctional_apply]
  change ((periodFunctional form).comp (push j (continuousMap L))) c = periodFunctional (pull L form) c
  apply W863PrismSupport.agree_on_support
  intro s hs
  rw [LinearMap.comp_apply, push_single]
  simp only [periodFunctional, Finsupp.linearCombination_single,
    simplex_period L form s (hc s (Finsupp.mem_support_iff.mp hs))]

end W863LinearPeriods
