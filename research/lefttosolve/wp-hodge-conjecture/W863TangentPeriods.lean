import W863RegisteredStokes
import W863TangentFactorization

/-! The exact off-diagonal tests in the Hodge registration have zero period
on boundaries of smooth rational chains supported in X. Closedness is used
only on the registered chart tangent spaces. -/

namespace W863TangentPeriods

open OMA.S_wp_hodge_conjecture
open W863RegisteredStokes W863SmoothFacePeriod W863TangentFactorization
open W863SimplexInterior W863CoordinateExterior W863Periods MeasureTheory
open scoped BigOperators
local notation "Δᵃ" => OMA.S_wp_hodge_conjecture.stdSimplex

/-- The exterior derivative vanishes on the tangent axes almost everywhere on
a smooth simplex in X. -/
theorem exterior_simplex_zero {n d k : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X)
    {ω : AmbientForm (HSpace n) (2*k)} (ht : OffDiagonalTest X d k ω)
    (s : Simplex (2*k+1) (HSpace n)) (inside : ∀ t, s t ∈ X) (smooth : IsSmoothSimplex s) :
    simplexPeriod (extDeriv ω) s = 0 := by
  obtain ⟨g, hg, agree⟩ := smooth
  let S := Δᵃ (2*k+1)
  let f := fun u => extDeriv ω (g u) (fun i => fderiv ℝ g u (axis i))
  have ae : interior S =ᵐ[volume] S :=
    interior_ae_eq_of_null_frontier ((convex_domain (2*k+1)).addHaar_frontier volume)
  calc
    simplexPeriod (extDeriv ω) s = ∫ u in S, f u :=
      eval_extension _ s ⟨g, hg, agree⟩ g agree
    _ = ∫ u in interior S, f u := setIntegral_congr_set ae.symm
    _ = ∫ _u in interior S, (0 : ℂ) := by
      apply setIntegral_congr_fun isOpen_interior.measurableSet
      intro u hu
      exact closed_on_simplex hX ht s inside g agree hu ((hg 1).differentiable one_ne_zero u) axis
    _ = 0 := by simp

theorem exterior_period_zero {n d k : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X)
    {ω : AmbientForm (HSpace n) (2*k)} (ht : OffDiagonalTest X d k ω)
    (b : Chain (2*k+1) (HSpace n)) (inside : ChainIn X b) (smooth : IsSmoothChain b) :
    period (extDeriv ω) b = 0 := by
  classical
  unfold period Finsupp.sum
  apply Finset.sum_eq_zero
  intro s hs
  have hn := Finsupp.mem_support_iff.mp hs
  change (b s : ℂ) * simplexPeriod (extDeriv ω) s = 0
  rw [exterior_simplex_zero hX ht s (inside s hn) (smooth s hn), mul_zero]

theorem smooth_boundary_zero {n d k : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X)
    {ω : AmbientForm (HSpace n) (2*k)} (ht : OffDiagonalTest X d k ω)
    (b : Chain (2*k+1) (HSpace n)) (inside : ChainIn X b) (smooth : IsSmoothChain b) :
    period ω (boundary (2*k) b) = 0 :=
  (boundary_stokes ω (ht.1 1) b smooth).trans (exterior_period_zero hX ht b inside smooth)

/-- The periods in the registration agree across every smooth filling inside X. -/
theorem equal_period_of_filling {n d k : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X)
    {ω : AmbientForm (HSpace n) (2*k)} (ht : OffDiagonalTest X d k ω)
    (c a : Chain (2*k) (HSpace n)) (b : Chain (2*k+1) (HSpace n))
    (inside : ChainIn X b) (smooth : IsSmoothChain b) (fill : boundary (2*k) b = c-a) :
    period ω c = period ω a := by
  have h := smooth_boundary_zero hX ht b inside smooth
  rw [fill, ← periodFunctional_apply, map_sub, periodFunctional_apply, periodFunctional_apply] at h
  exact sub_eq_zero.mp h

/-- Passing the full family of period tests is invariant under smooth supported fillings. -/
theorem tests_iff {n d k : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X)
    (c a : Chain (2*k) (HSpace n)) (b : Chain (2*k+1) (HSpace n))
    (inside : ChainIn X b) (smooth : IsSmoothChain b) (fill : boundary (2*k) b = c-a) :
    (∀ ω : AmbientForm (HSpace n) (2*k), OffDiagonalTest X d k ω → period ω c = 0) ↔
    (∀ ω : AmbientForm (HSpace n) (2*k), OffDiagonalTest X d k ω → period ω a = 0) := by
  constructor
  · intro h ω ht
    exact (equal_period_of_filling hX ht c a b inside smooth fill).symm.trans (h ω ht)
  · intro h ω ht
    exact (equal_period_of_filling hX ht c a b inside smooth fill).trans (h ω ht)

end W863TangentPeriods
