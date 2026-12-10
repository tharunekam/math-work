import W863FormCoordinates
import W863SmoothFacePeriod
import W863Periods
import W863ChartTransport
import W863PrismSupport

/-! A smooth ambient map pushes smooth simplices forward. Evaluation of the
registered period after this push is exactly evaluation of the differential
pullback before it. No injectivity, support restriction, or regularity of
the form is required for this naturality identity. -/
namespace W863SmoothMapPeriods

open OMA.S_wp_hodge_conjecture W863ChartTransport W863Periods W863SimplexInterior
open W863CoordinateExterior W863SmoothFacePeriod MeasureTheory

variable {m n j : ℕ}

theorem smooth_simplex (S : C(HSpace m,HSpace n)) (hS : ∀ r : ℕ, ContDiff ℝ r S)
    (s : Simplex j (HSpace m)) (hs : IsSmoothSimplex s) :
    IsSmoothSimplex (S.comp s) := by
  obtain ⟨g,hg,agrees⟩ := hs
  exact ⟨S ∘ g, fun r => (hS r).comp (hg r), fun t => congrArg S (agrees t)⟩

theorem simplex_period (S : C(HSpace m,HSpace n)) (hS : ∀ r : ℕ, ContDiff ℝ r S)
    (ω : AmbientForm (HSpace n) j) (s : Simplex j (HSpace m)) (hs : IsSmoothSimplex s) :
    simplexPeriod ω (S.comp s) = simplexPeriod (W863FormCoordinates.pull S ω) s := by
  obtain ⟨g,hg,agrees⟩ := hs
  have original : IsSmoothSimplex s := ⟨g,hg,agrees⟩
  rw [eval_extension ω _ (smooth_simplex S hS s original) (S ∘ g) (fun t => congrArg S (agrees t)),
    eval_extension (W863FormCoordinates.pull S ω) s original g agrees]
  apply setIntegral_congr_fun (W863SimplexSlice.closed_domain j).measurableSet
  intro x _
  change ω (S (g x)) (fun i => fderiv ℝ (S ∘ g) x (axis i)) =
    W863FormCoordinates.pull S ω (g x) (fun i => fderiv ℝ g x (axis i))
  rw [fderiv_comp x ((hS 1).differentiable one_ne_zero _) ((hg 1).differentiable one_ne_zero _)]
  rfl

/-- Linearization only needs agreement on the actual finite support. It
automatically sums coefficients of simplices having the same image. -/
theorem period_push_of_agreement (S : C(HSpace m,HSpace n)) (ω : AmbientForm (HSpace n) j)
    (η : AmbientForm (HSpace m) j) (c : Chain j (HSpace m))
    (agree : ∀ s ∈ c.support, simplexPeriod ω (S.comp s) = simplexPeriod η s) :
    period ω (push j S c) = period η c := by
  rw [← periodFunctional_apply, ← periodFunctional_apply]
  change ((periodFunctional ω).comp (push j S)) c = periodFunctional η c
  apply W863PrismSupport.agree_on_support
  intro s hs
  rw [LinearMap.comp_apply, push_single]
  simp only [periodFunctional, Finsupp.linearCombination_single, agree s hs]

theorem period_push (S : C(HSpace m,HSpace n)) (hS : ∀ r : ℕ, ContDiff ℝ r S)
    (ω : AmbientForm (HSpace n) j) (c : Chain j (HSpace m)) (hc : IsSmoothChain c) :
    period ω (push j S c) = period (W863FormCoordinates.pull S ω) c :=
  period_push_of_agreement S ω _ c (fun s hs =>
    simplex_period S hS ω s (hc s (Finsupp.mem_support_iff.mp hs)))

end W863SmoothMapPeriods
