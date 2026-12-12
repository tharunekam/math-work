import W863IntrinsicPeriod
import W863PullbackRegularity
import W863SmoothFacePeriod

/-! Complex linearity of the registered period in a smooth ambient form,
and extension-independent linear combinations of intrinsic coefficients.
Candidate integration; no kernel verdict. -/
namespace W863IntrinsicLinearity

open OMA.S_wp_hodge_conjecture W863IntrinsicPeriod W863ChartTracePeriods
open W863SimplexInterior W863CoordinateExterior W863SmoothFacePeriod
open MeasureTheory
open scoped ContDiff BigOperators

local notation "Δᵃ" => OMA.S_wp_hodge_conjecture.stdSimplex

variable {n j : ℕ}

/-- The actual scalar integrand of a smooth simplex extension is integrable
on the closed compact affine simplex, including degree zero. -/
theorem integrable_eval (form : AmbientForm (HSpace n) j)
    (hform : ContDiff ℝ 1 form) (g : Param j → HSpace n)
    (hg : ContDiff ℝ 2 g) :
    IntegrableOn (fun u => form (g u) (fun i => fderiv ℝ g u (axis i))) (Δᵃ j) := by
  have hA : ContDiff ℝ 1 (form ∘ g) := hform.comp (hg.of_le (by norm_num))
  have hd : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have h := W863PullbackRegularity.contDiff_alternating_apply (form ∘ g)
    (fun i u => fderiv ℝ g u (axis i)) hA
    (fun _ => hd.clm_apply contDiff_const)
  exact h.continuous.continuousOn.integrableOn_compact (W863SimplexSlice.compact_domain j)

/-- Addition is valid because both scalar integrands are integrable;
the definition of the totalized integral alone would not suffice. -/
theorem simplex_add (form η : AmbientForm (HSpace n) j)
    (hform : ContDiff ℝ 1 form) (hη : ContDiff ℝ 1 η)
    (s : Simplex j (HSpace n)) (hs : IsSmoothSimplex s) :
    simplexPeriod (form + η) s = simplexPeriod form s + simplexPeriod η s := by
  obtain ⟨g,hg,agree⟩ := hs
  have hs' : IsSmoothSimplex s := ⟨g,hg,agree⟩
  rw [eval_extension (form + η) s hs' g agree, eval_extension form s hs' g agree,
    eval_extension η s hs' g agree]
  simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply]
  exact integral_add (integrable_eval form hform g (hg 2)) (integrable_eval η hη g (hg 2))

theorem simplex_smul (z : ℂ) (form : AmbientForm (HSpace n) j)
    (s : Simplex j (HSpace n)) (hs : IsSmoothSimplex s) :
    simplexPeriod (z • form) s = z * simplexPeriod form s := by
  obtain ⟨g,hg,agree⟩ := hs
  have hs' : IsSmoothSimplex s := ⟨g,hg,agree⟩
  rw [eval_extension (z • form) s hs' g agree, eval_extension form s hs' g agree]
  simp only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  exact integral_const_mul z _

theorem period_add (form η : AmbientForm (HSpace n) j)
    (hform : ContDiff ℝ 1 form) (hη : ContDiff ℝ 1 η)
    (s : Chain j (HSpace n)) (hs : IsSmoothChain s) :
    period (form + η) s = period form s + period η s := by
  classical
  unfold period Finsupp.sum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  change (↑(s t) : ℂ) * simplexPeriod (form + η) t =
    (↑(s t) : ℂ) * simplexPeriod form t + (↑(s t) : ℂ) * simplexPeriod η t
  rw [simplex_add form η hform hη t (hs t (Finsupp.mem_support_iff.mp ht)), mul_add]

theorem period_smul (z : ℂ) (form : AmbientForm (HSpace n) j)
    (s : Chain j (HSpace n)) (hs : IsSmoothChain s) :
    period (z • form) s = z * period form s := by
  classical
  unfold period Finsupp.sum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  change (↑(s t) : ℂ) * simplexPeriod (z • form) t =
    z * ((↑(s t) : ℂ) * simplexPeriod form t)
  rw [simplex_smul z form t (hs t (Finsupp.mem_support_iff.mp ht))]
  ring

variable {d : ℕ} {X : Set (HSpace n)}
open W863ProjectiveAtlas

theorem extends_add {β γ : Data d X → AmbientForm (HChartSpace d) j}
    {form η : AmbientForm (HSpace n) j} (hform : Extends β form) (hη : Extends γ η) :
    Extends (β + γ) (form + η) := by
  intro c q hq
  ext v
  have a := congrArg (fun A : HChartSpace d [⋀^Fin j]→L[ℝ] ℂ => A v) (hform c q hq)
  have b := congrArg (fun A : HChartSpace d [⋀^Fin j]→L[ℝ] ℂ => A v) (hη c q hq)
  simpa only [Pi.add_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply] using congrArg₂ (· + ·) a b

theorem extends_smul (z : ℂ) {β : Data d X → AmbientForm (HChartSpace d) j}
    {form : AmbientForm (HSpace n) j} (hform : Extends β form) :
    Extends (z • β) (z • form) := by
  intro c q hq
  ext v
  have a := congrArg (fun A : HChartSpace d [⋀^Fin j]→L[ℝ] ℂ => A v) (hform c q hq)
  simpa only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply] using congrArg (fun w : ℂ => z • w) a

/-- Any extension of a sum has the sum of the periods of two smooth
extensions. In particular the output extension need not be smooth. -/
theorem intrinsic_add (hX : SmoothProj n d X)
    {β γ : Data d X → AmbientForm (HChartSpace d) j}
    {form η θ : AmbientForm (HSpace n) j} (hform : Extends β form) (hη : Extends γ η)
    (hθ : Extends (β + γ) θ) (sform : ContDiff ℝ 1 form) (sη : ContDiff ℝ 1 η)
    (s : Chain j (HSpace n)) (inside : ChainIn X s) (smooth : IsSmoothChain s) :
    period θ s = period form s + period η s :=
  (period_eq_of_chart hX (same_trace hθ (extends_add hform hη)) s inside smooth).trans
    (period_add form η sform sη s smooth)

/-- Scaling needs no integrability hypothesis in the totalized Bochner
integral; extension independence still needs the supported smooth chain. -/
theorem intrinsic_smul (hX : SmoothProj n d X) (z : ℂ)
    {β : Data d X → AmbientForm (HChartSpace d) j}
    {form θ : AmbientForm (HSpace n) j} (hform : Extends β form) (hθ : Extends (z • β) θ)
    (s : Chain j (HSpace n)) (inside : ChainIn X s) (smooth : IsSmoothChain s) :
    period θ s = z * period form s :=
  (period_eq_of_chart hX (same_trace hθ (extends_smul z hform)) s inside smooth).trans
    (period_smul z form s smooth)

end W863IntrinsicLinearity
