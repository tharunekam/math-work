import W863TangentFactorization
import W863SmoothFacePeriod

/-! Staged: registered periods depend only on tangent traces, even for
ambient extensions that differ off X. No closedness or Stokes hypothesis.
No native verdict. -/

namespace W863TangentTracePeriods

open OMA.S_wp_hodge_conjecture
open W863TangentFactorization W863SimplexInterior W863SmoothFacePeriod
open W863CoordinateExterior MeasureTheory Filter
open scoped Topology BigOperators

local notation "Δᵃ" => OMA.S_wp_hodge_conjecture.stdSimplex

/-- Equality of both forms on the registered holomorphic lifts in dimension d.
This is a stronger hypothesis than agreement on one chart per point. -/
def SameTrace {n d j : ℕ} (X : Set (HSpace n))
    (ω η : AmbientForm (HSpace n) j) : Prop :=
  ∀ (U : Set (HChartSpace d)) (z : HChartSpace d → Fin (n+1) → ℂ),
    HolLiftInto X U z → ∀ p ∈ U, ∀ v : Fin j → HChartSpace d,
      ω (projPt (z p)) (fun i => fderiv ℝ (fun t => projPt (z t)) p (v i)) =
      η (projPt (z p)) (fun i => fderiv ℝ (fun t => projPt (z t)) p (v i))

/-- The arbitrary real parametrization need not be immersive or holomorphic. -/
theorem equal_on_param {n d j : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n d X) {ω η : AmbientForm (HSpace n) j}
    (h : SameTrace (d := d) X ω η)
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {G : A → HSpace n} {u : A} (hd : DifferentiableAt ℝ G u)
    (inside : ∀ᶠ x in 𝓝 u, G x ∈ X) (v : Fin j → A) :
    ω (G u) (fun i => fderiv ℝ G u (v i)) =
      η (G u) (fun i => fderiv ℝ G u (v i)) := by
  obtain ⟨U, z, p, hz, hp, he, D, hD⟩ := chart_factor hX hd inside
  rw [hD, ← he]
  exact h U z hz p hp (fun i => D (v i))

/-- Interior germ comparison suffices; the affine simplex frontier is null. -/
theorem simplex_period_eq {n d j : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n d X) {ω η : AmbientForm (HSpace n) j}
    (h : SameTrace (d := d) X ω η)
    (s : Simplex j (HSpace n)) (inside : ∀ t, s t ∈ X)
    (smooth : IsSmoothSimplex s) :
    simplexPeriod ω s = simplexPeriod η s := by
  obtain ⟨G, hG, agree⟩ := smooth
  have hs : IsSmoothSimplex s := ⟨G, hG, agree⟩
  have ae : interior (Δᵃ j) =ᵐ[volume] Δᵃ j :=
    interior_ae_eq_of_null_frontier ((convex_domain j).addHaar_frontier volume)
  rw [eval_extension ω s hs G agree, eval_extension η s hs G agree,
    ← setIntegral_congr_set ae, ← setIntegral_congr_set ae]
  apply setIntegral_congr_fun isOpen_interior.measurableSet
  intro u hu
  refine equal_on_param hX h ((hG 1).differentiable one_ne_zero u) ?_ axis
  filter_upwards [mem_interior_iff_mem_nhds.mp hu] with y hy
  have he := agree (bary y hy)
  rw [affine_bary] at he
  rw [he]
  exact inside (bary y hy)

/-- Equality for finite rational chains, not merely cycles. -/
theorem period_eq {n d j : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n d X) {ω η : AmbientForm (HSpace n) j}
    (h : SameTrace (d := d) X ω η)
    (c : Chain j (HSpace n)) (inside : ChainIn X c)
    (smooth : IsSmoothChain c) :
    period ω c = period η c := by
  classical
  unfold period Finsupp.sum
  apply Finset.sum_congr rfl
  intro s hs
  have hn := Finsupp.mem_support_iff.mp hs
  rw [simplex_period_eq hX h s (inside s hn) (smooth s hn)]

end W863TangentTracePeriods
