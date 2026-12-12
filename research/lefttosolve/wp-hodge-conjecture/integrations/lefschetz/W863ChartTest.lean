import W863ArbitraryHolLift
import W863TestRestriction

/-! Staged reduction of the registered universal test to immersion charts.
The same rotation exponents are used in every chart and every lift. -/
namespace W863ChartTest

open OMA.S_wp_hodge_conjecture W863ProjectiveAtlas W863ArbitraryHolLift
open W863TestRestriction Set
open scoped ContDiff

variable {n d k a b : ℕ} {X : Set (HSpace n)}
  {form : AmbientForm (HSpace n) (2*k)}

/-- Only test the actual immersion charts of the registered variety. -/
def ChartLaw (X : Set (HSpace n)) (d k : ℕ)
    (form : AmbientForm (HSpace n) (2*k)) (a b : ℕ) : Prop :=
  ∀ (c : Data d X) (p : HChartSpace d), p ∈ c.U →
    let T := fderiv ℝ c.geom p
    (∀ v : Fin (2*k+1) → HChartSpace d,
      extDeriv form (c.geom p) (fun i => T (v i)) = 0) ∧
    ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace d,
      form (c.geom p) (fun i => T (z • v i)) =
        (z^a * (star z)^b) * form (c.geom p) (fun i => T (v i))

/-- Chart tests imply the two clauses on lifts in *any* parameter dimension.
The complex-linear factor is crucial for the second clause. -/
theorem law_of_chart (hX : SmoothProj n d X)
    (law : ChartLaw X d k form a b) (e : ℕ) : Law X e k form a b := by
  intro U g hg u hu
  let x : X := ⟨projPt (g u), (hg.2.2 u hu).2⟩
  obtain ⟨c,hc⟩ := exists_center hX x
  have hV : projPt (g u) ∈ c.V := by
    have h := c.base_mem
    rw [hc] at h
    exact h
  let p := c.coord (projPt (g u))
  obtain ⟨hp,he,D,hD⟩ := chart_tangent_factor c hg hu hV
  change p ∈ c.U at hp
  change c.geom p = projPt (g u) at he
  let T := fderiv ℝ c.geom p
  let A := fderiv ℝ (fun t => projPt (g t)) u
  have unrot (v : HChartSpace e) : T (D v) = A v :=
    (DFunLike.congr_fun hD v).symm
  have rot (z : ℂ) (v : HChartSpace e) : T (z • D v) = A (z • v) := by
    rw [← D.map_smul, unrot]
  obtain ⟨closed, weighted⟩ := law c p hp
  constructor
  · intro v
    have h := closed (fun i => D (v i))
    change extDeriv form (c.geom p) (fun i => T (D (v i))) = 0 at h
    simpa only [he, unrot] using h
  · intro z hz v
    have h := weighted z hz (fun i => D (v i))
    change form (c.geom p) (fun i => T (z • D (v i))) =
      (z^a * (star z)^b) * form (c.geom p) (fun i => T (D (v i))) at h
    simpa only [he, rot, unrot] using h

/-- In the registered dimension the chart criterion is equivalent to Law. -/
theorem chart_law_iff (hX : SmoothProj n d X) :
    ChartLaw X d k form a b ↔ Law X d k form a b := by
  constructor
  · intro h
    exact law_of_chart hX h d
  · intro h c p hp
    exact h c.U c.z c.lift p hp

/-- A single global weight and smoothness plus the chart criterion suffice
for the exact registered OffDiagonalTest. -/
theorem test_of_chart (hX : SmoothProj n d X)
    (smooth : ∀ r : ℕ, ContDiff ℝ r form)
    (degree : a+b = 2*k) (off : a ≠ b)
    (law : ChartLaw X d k form a b) : OffDiagonalTest X d k form := by
  exact ⟨smooth, a, b, degree, off, law_of_chart hX law d⟩

/-- The registered test is exactly the smooth fixed-character chart criterion. -/
theorem test_iff_chart (hX : SmoothProj n d X) :
    OffDiagonalTest X d k form ↔
      (∀ r : ℕ, ContDiff ℝ r form) ∧ ∃ a b : ℕ,
        a+b = 2*k ∧ a ≠ b ∧ ChartLaw X d k form a b := by
  constructor
  · rintro ⟨smooth, a, b, degree, off, law⟩
    exact ⟨smooth, a, b, degree, off, (chart_law_iff hX).2 law⟩
  · rintro ⟨smooth, a, b, degree, off, law⟩
    exact test_of_chart hX smooth degree off law

/-- On a registered smooth projective variety the same ambient test and
character work in every holomorphic parameter dimension, not just smaller
ones. No claim is made for a nonsmooth target. -/
theorem test_any_dimension (hX : SmoothProj n d X)
    (test : OffDiagonalTest X d k form) (e : ℕ) : OffDiagonalTest X e k form := by
  obtain ⟨smooth, a, b, degree, off, law⟩ := test
  exact ⟨smooth, a, b, degree, off, law_of_chart hX ((chart_law_iff hX).2 law) e⟩

end W863ChartTest
