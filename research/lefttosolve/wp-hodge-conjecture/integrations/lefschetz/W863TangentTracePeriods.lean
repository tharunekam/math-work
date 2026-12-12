import W863TangentFactorization
import W863SmoothFacePeriod

/-! Staged: registered periods depend only on tangent traces, even for
ambient extensions that differ off X. No closedness or Stokes hypothesis.
No native verdict. -/

namespace W863TangentTracePeriods

open OMA.S_wp_hodge_conjecture
open W863TangentFactorization W863SimplexInterior W863SmoothFacePeriod
open W863CoordinateExterior MeasureTheory Filter Set
open scoped Topology BigOperators

local notation "Δᵃ" => OMA.S_wp_hodge_conjecture.stdSimplex

/-- Equality of both forms on the registered holomorphic lifts in dimension d.
The chart comparison adapter proves sufficiency of agreement in immersion charts. -/
def SameTrace {n d j : ℕ} (X : Set (HSpace n))
    (form other : AmbientForm (HSpace n) j) : Prop :=
  ∀ (U : Set (HChartSpace d)) (z : HChartSpace d → Fin (n+1) → ℂ),
    HolLiftInto X U z → ∀ p ∈ U, ∀ v : Fin j → HChartSpace d,
      form (projPt (z p)) (fun i => fderiv ℝ (fun t => projPt (z t)) p (v i)) =
      other (projPt (z p)) (fun i => fderiv ℝ (fun t => projPt (z t)) p (v i))

/-- The arbitrary real parametrization need not be immersive or holomorphic. -/
theorem equal_on_param {n d j : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n d X) {form other : AmbientForm (HSpace n) j}
    (h : SameTrace (d := d) X form other)
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {G : A → HSpace n} {u : A} (hd : DifferentiableAt ℝ G u)
    (inside : ∀ᶠ x in 𝓝 u, G x ∈ X) (v : Fin j → A) :
    form (G u) (fun i => fderiv ℝ G u (v i)) =
      other (G u) (fun i => fderiv ℝ G u (v i)) := by
  obtain ⟨U, z, p, hz, hp, he, D, hD⟩ := chart_factor hX hd inside
  rw [hD, ← he]
  exact h U z hz p hp (fun i => D (v i))

/-- Interior germ comparison suffices; the affine simplex frontier is null. -/
theorem simplex_period_eq {n d j : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n d X) {form other : AmbientForm (HSpace n) j}
    (h : SameTrace (d := d) X form other)
    (s : Simplex j (HSpace n)) (inside : ∀ t, s t ∈ X)
    (smooth : IsSmoothSimplex s) :
    simplexPeriod form s = simplexPeriod other s := by
  obtain ⟨G, hG, agree⟩ := smooth
  have hs : IsSmoothSimplex s := ⟨G, hG, agree⟩
  have ae : interior (Δᵃ j) =ᵐ[volume] Δᵃ j :=
    interior_ae_eq_of_null_frontier ((convex_domain j).addHaar_frontier volume)
  rw [eval_extension form s hs G agree, eval_extension other s hs G agree,
    ← setIntegral_congr_set ae, ← setIntegral_congr_set ae]
  apply setIntegral_congr_fun isOpen_interior.measurableSet
  intro u hu
  refine equal_on_param hX h ((hG 1).differentiable one_ne_zero u) ?_ axis
  filter_upwards [mem_interior_iff_mem_nhds.mp hu] with y hy
  have he : G (affine (bary y hy)) = s (bary y hy) := agree (bary y hy)
  rw [affine_bary] at he
  rw [he]
  exact inside (bary y hy)

/-- Equality for finite rational chains, not merely cycles. -/
theorem period_eq {n d j : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n d X) {form other : AmbientForm (HSpace n) j}
    (h : SameTrace (d := d) X form other)
    (c : Chain j (HSpace n)) (inside : ChainIn X c)
    (smooth : IsSmoothChain c) :
    period form c = period other c := by
  classical
  unfold period Finsupp.sum
  apply Finset.sum_congr rfl
  intro s hs
  have hn := Finsupp.mem_support_iff.mp hs
  change (c s : ℂ) * simplexPeriod form s = (c s : ℂ) * simplexPeriod other s
  rw [simplex_period_eq hX h s (inside s hn) (smooth s hn)]

end W863TangentTracePeriods
