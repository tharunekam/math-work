import W863LocalChartForms
import W863ChartTracePeriods
import W863ChartClosedPullback

/-! Conditional intrinsic period value on a supported smooth chain.
The ambient extension need not be chosen linearly or uniquely.
Candidate integration; the imported dependencies have native verification. -/
namespace W863IntrinsicPeriod

open OMA.S_wp_hodge_conjecture W863ProjectiveAtlas
open W863LocalChartForms W863ChartTracePeriods
open scoped ContDiff

variable {n d j : ℕ} {X : Set (HSpace n)}

/-- The pullback identity as a relation; no choice of extension is built in. -/
def Extends (β : Data d X → AmbientForm (HChartSpace d) j)
    (form : AmbientForm (HSpace n) j) : Prop :=
  ∀ (c : Data d X) p, p ∈ c.U →
    (form (c.geom p)).compContinuousLinearMap (fderiv ℝ c.geom p) = β c p

theorem same_trace {β : Data d X → AmbientForm (HChartSpace d) j}
    {form η : AmbientForm (HSpace n) j} (hform : Extends β form)
    (hη : Extends β η) : SameChartTrace X d form η := by
  intro c p hp v
  have h := (hform c p hp).trans (hη c p hp).symm
  exact congrArg (fun A : HChartSpace d [⋀^Fin j]→L[ℝ] ℂ => A v) h

/-- A smooth supported chain has a uniquely specified value on compatible
smooth intrinsic chart coefficients, independent of the ambient extension. -/
theorem value_exists_unique (hX : SmoothProj n d X) (hclosed : IsClosed X)
    (β : Data d X → AmbientForm (HChartSpace d) j)
    (hs : ∀ c, ContDiffOn ℝ ∞ (β c) c.U) (hc : Compatible β)
    (s : Chain j (HSpace n)) (inside : ChainIn X s) (smooth : IsSmoothChain s) :
    ∃! z : ℂ, ∃ form : AmbientForm (HSpace n) j,
      ContDiff ℝ ∞ form ∧ Extends β form ∧ period form s = z := by
  obtain ⟨form, hform, hp⟩ := extend_compatible hX hclosed β hs hc
  refine ⟨period form s, ⟨form, hform, hp, rfl⟩, ?_⟩
  intro z hz
  obtain ⟨η, _, hη, he⟩ := hz
  exact he.symm.trans (period_eq_of_chart hX (same_trace hη hp) s inside smooth)

variable {k a b : ℕ}

/-- Closed, pure-character chart coefficients have an actual registered
off-diagonal extension, conditional on the staged chart adapters. -/
theorem exists_test_extension (hX : SmoothProj n d X) (hclosed : IsClosed X)
    (β : Data d X → AmbientForm (HChartSpace d) (2*k))
    (hs : ∀ c, ContDiffOn ℝ ∞ (β c) c.U) (hc : Compatible β)
    (degree : a+b = 2*k) (off : a ≠ b)
    (closed : ∀ (c : Data d X) p, p ∈ c.U → extDeriv (β c) p = 0)
    (weighted : ∀ (c : Data d X) p, p ∈ c.U → ∀ z : ℂ, ‖z‖ = 1 →
      ∀ v : Fin (2*k) → HChartSpace d,
      β c p (fun i => z • v i) = (z^a * (star z)^b) * β c p v) :
    ∃ form : AmbientForm (HSpace n) (2*k),
      Extends β form ∧ OffDiagonalTest X d k form := by
  obtain ⟨form, hform, hp⟩ := extend_compatible hX hclosed β hs hc
  refine ⟨form, hp, W863ChartClosedPullback.test_of_pullbacks hX β ?_
    degree off hp closed weighted⟩
  intro r
  exact contDiff_infty.mp hform r

/-- The registered annihilation hypothesis kills the value of *every*
ambient extension of the given intrinsic coefficients, even an extension
that was not shown to be an off-diagonal test itself. -/
theorem annihilates_extension (hX : SmoothProj n d X) (hclosed : IsClosed X)
    (β : Data d X → AmbientForm (HChartSpace d) (2*k))
    (hs : ∀ c, ContDiffOn ℝ ∞ (β c) c.U) (hc : Compatible β)
    (degree : a+b = 2*k) (off : a ≠ b)
    (closed : ∀ (c : Data d X) p, p ∈ c.U → extDeriv (β c) p = 0)
    (weighted : ∀ (c : Data d X) p, p ∈ c.U → ∀ z : ℂ, ‖z‖ = 1 →
      ∀ v : Fin (2*k) → HChartSpace d,
      β c p (fun i => z • v i) = (z^a * (star z)^b) * β c p v)
    (s : Chain (2*k) (HSpace n)) (inside : ChainIn X s) (smooth : IsSmoothChain s)
    (vanish : ∀ form : AmbientForm (HSpace n) (2*k),
      OffDiagonalTest X d k form → period form s = 0)
    {η : AmbientForm (HSpace n) (2*k)} (hη : Extends β η) :
    period η s = 0 := by
  obtain ⟨form, hform, ht⟩ := exists_test_extension hX hclosed β hs hc degree off closed weighted
  exact (period_eq_of_chart hX (same_trace hη hform) s inside smooth).trans (vanish form ht)

end W863IntrinsicPeriod
