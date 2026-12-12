import W863ChartTest
import W863CoordinateExterior

/-! Exterior differentiation is local on the open chart domain. A chartwise
pullback identity with closed, fixed-character coefficients gives the exact
registered test. No ambient closedness or global manifold retraction is needed. -/
namespace W863ChartClosedPullback

open OMA.S_wp_hodge_conjecture W863ProjectiveAtlas W863ChartTest
open Set Filter
open scoped Topology ContDiff

/-- A germ of the pullback, rather than a global equality on the ambient
parameter space, suffices to transfer closedness. -/
theorem closed_pullback_germ {P E : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : ℕ} {r : ℕ∞ω} {g : P → E} {p : P}
    {form : AmbientForm E j} {β : AmbientForm P j}
    (hform : DifferentiableAt ℝ form (g p)) (hg : ContDiffAt ℝ r g p)
    (hr : minSmoothness ℝ 2 ≤ r)
    (agree : (fun q => (form (g q)).compContinuousLinearMap (fderiv ℝ g q)) =ᶠ[𝓝 p] β)
    (closed : extDeriv β p = 0) :
    ∀ v : Fin (j+1) → P, extDeriv form (g p) (fun i => fderiv ℝ g p (v i)) = 0 := by
  have h := agree.extDeriv_eq
  rw [extDeriv_pullback hform hg hr, closed] at h
  intro v
  exact congrArg (fun L : P [⋀^Fin (j+1)]→L[ℝ] ℂ => L v) h

variable {n d k a b : ℕ} {X : Set (HSpace n)}
  {form : AmbientForm (HSpace n) (2*k)}

/-- The intrinsic chart coefficients are allowed to be totalized arbitrarily
outside each open domain. Only their local equality, closedness and the
single fixed rotation character are used. -/
theorem chart_law_of_pullbacks
    (β : Data d X → AmbientForm (HChartSpace d) (2*k))
    (smooth : ContDiff ℝ 1 form)
    (pull : ∀ (c : Data d X) p, p ∈ c.U →
      (form (c.geom p)).compContinuousLinearMap (fderiv ℝ c.geom p) = β c p)
    (closed : ∀ (c : Data d X) p, p ∈ c.U → extDeriv (β c) p = 0)
    (weighted : ∀ (c : Data d X) p, p ∈ c.U → ∀ z : ℂ, ‖z‖ = 1 →
      ∀ v : Fin (2*k) → HChartSpace d,
      β c p (fun i => z • v i) = (z^a * (star z)^b) * β c p v) :
    ChartLaw X d k form a b := by
  intro c p hp
  have hg : ContDiffAt ℝ ∞ c.geom p :=
    (W863HolomorphicCharts.projected c.lift).contDiffAt (c.lift.1.mem_nhds hp)
  have germ : (fun q => (form (c.geom q)).compContinuousLinearMap
      (fderiv ℝ c.geom q)) =ᶠ[𝓝 p] β c :=
    Filter.mem_of_superset (c.lift.1.mem_nhds hp) (fun q hq => pull c q hq)
  have hg₂ : ContDiffAt ℝ 2 c.geom p := contDiffAt_infty.mp hg 2
  have hr₂ : minSmoothness ℝ 2 ≤ (2 : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]
  constructor
  · exact closed_pullback_germ (r := (2 : ℕ∞ω))
      (smooth.differentiable one_ne_zero (c.geom p)) hg₂ hr₂ germ (closed c p hp)
  · intro z hz v
    have h := weighted c p hp z hz v
    rw [← pull c p hp] at h
    exact h

/-- The chartwise comparison supplies the registration's off-diagonal test,
conditional on the existing complex-linear factorization for arbitrary lifts. -/
theorem test_of_pullbacks (hX : SmoothProj n d X)
    (β : Data d X → AmbientForm (HChartSpace d) (2*k))
    (smooth : ∀ r : ℕ, ContDiff ℝ r form) (degree : a+b = 2*k) (off : a ≠ b)
    (pull : ∀ (c : Data d X) p, p ∈ c.U →
      (form (c.geom p)).compContinuousLinearMap (fderiv ℝ c.geom p) = β c p)
    (closed : ∀ (c : Data d X) p, p ∈ c.U → extDeriv (β c) p = 0)
    (weighted : ∀ (c : Data d X) p, p ∈ c.U → ∀ z : ℂ, ‖z‖ = 1 →
      ∀ v : Fin (2*k) → HChartSpace d,
      β c p (fun i => z • v i) = (z^a * (star z)^b) * β c p v) :
    OffDiagonalTest X d k form :=
  test_of_chart hX smooth degree off (chart_law_of_pullbacks β (smooth 1) pull closed weighted)

end W863ChartClosedPullback
