import W863AffineStokes
import W863SmoothFacePeriod
import W863PullbackRegularity
import W863Periods

/-! Stokes' formula for the exact rational boundary and period of the registered
Hodge problem, on smooth simplices and smooth chains. The degree j is arbitrary.
No assumptions about algebraic supports or projective tangent spaces enter this
ambient identity. -/

namespace W863RegisteredStokes

open OMA.S_wp_hodge_conjecture W863Periods W863AffineStokes
open W863SimplexInterior W863SimplexFaces W863SmoothFacePeriod
open W863PullbackRegularity W863CoordinateExterior MeasureTheory
open scoped BigOperators
local notation "Δᵃ" => OMA.S_wp_hodge_conjecture.stdSimplex

theorem simplex_stokes {n j : ℕ} (ω : AmbientForm (HSpace n) j) (hω : ContDiff ℝ 1 ω)
    (s : Simplex (j+1) (HSpace n)) (hs : IsSmoothSimplex s) :
    simplexPeriod (extDeriv ω) s =
      ∑ d : Fin (j+2), (-1 : ℂ)^d.val * simplexPeriod ω (simplexFace s d) := by
  obtain ⟨g, hg, ha⟩ := hs
  let β := pullback g ω
  have face (d : Fin (j+2)) : faceIntegral β d = simplexPeriod ω (simplexFace s d) :=
    (eval_face ω s d g hg ha).symm
  calc
    simplexPeriod (extDeriv ω) s = ∫ x in Δᵃ (j+1),
        extDeriv ω (g x) (fun i => fderiv ℝ g x (axis i)) :=
      eval_extension _ s ⟨g, hg, ha⟩ g ha
    _ = ∫ x in Δᵃ (j+1), extDeriv β x axis := by
      apply setIntegral_congr_fun (W863SimplexSlice.closed_domain _).measurableSet
      intro x _
      exact (pullback_extDeriv x (hω.differentiable one_ne_zero _)
        (hg 2).contDiffAt (by simp)).symm
    _ = ∑ d : Fin (j+2), (-1 : ℂ)^d.val * faceIntegral β d :=
      affine_stokes_of_coefficients β (differentiable_pullback g ω hω (hg 2))
        (contDiff_coefficient_pullback g ω hω (hg 2))
    _ = _ := Finset.sum_congr rfl fun d _ => congrArg (fun z => (-1 : ℂ)^d.val * z) (face d)

/-- Integrate over the registered alternating boundary of a smooth rational chain. -/
theorem boundary_stokes {n j : ℕ} (ω : AmbientForm (HSpace n) j) (hω : ContDiff ℝ 1 ω)
    (c : Chain (j+1) (HSpace n)) (hc : IsSmoothChain c) :
    period ω (boundary j c) = period (extDeriv ω) c := by
  classical
  let A := (periodFunctional ω).comp (boundary j)
  let B := periodFunctional (extDeriv ω)
  have single (s : Simplex (j+1) (HSpace n)) (hs : IsSmoothSimplex s) (q : ℚ) :
      A (Finsupp.single s q) = B (Finsupp.single s q) := by
    change periodFunctional ω (boundary j (Finsupp.single s q)) =
      periodFunctional (extDeriv ω) (Finsupp.single s q)
    simp only [boundary, Finsupp.linearCombination_single, map_smul, map_sum]
    simp only [periodFunctional, Finsupp.linearCombination_single, Rat.smul_def,
      Rat.cast_pow, Rat.cast_neg, Rat.cast_one, simplex_stokes ω hω s hs]
  have sumc : (∑ s ∈ c.support, Finsupp.single s (c s)) = c := Finsupp.sum_single c
  suffices equality : A c = B c by
    simpa only [A, B, LinearMap.comp_apply, periodFunctional_apply] using equality
  calc
    A c = A (∑ s ∈ c.support, Finsupp.single s (c s)) := congrArg A sumc.symm
    _ = B (∑ s ∈ c.support, Finsupp.single s (c s)) := by
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun s hs => single s (hc s (Finsupp.mem_support_iff.mp hs)) (c s)
    _ = B c := congrArg B sumc

theorem boundary_period_zero {n j : ℕ} (ω : AmbientForm (HSpace n) j)
    (hω : ContDiff ℝ 1 ω) (closed : ∀ x, extDeriv ω x = 0)
    (b : Chain (j+1) (HSpace n)) (hb : IsSmoothChain b) :
    period ω (boundary j b) = 0 := by
  rw [boundary_stokes ω hω b hb]
  simp [period, simplexPeriod, closed]

theorem equal_period_of_smooth_filling {n j : ℕ} (ω : AmbientForm (HSpace n) j)
    (hω : ContDiff ℝ 1 ω) (closed : ∀ x, extDeriv ω x = 0)
    (c a : Chain j (HSpace n)) (b : Chain (j+1) (HSpace n))
    (hb : IsSmoothChain b) (fill : boundary j b = c - a) :
    period ω c = period ω a := by
  have h := boundary_period_zero ω hω closed b hb
  rw [fill, ← periodFunctional_apply, map_sub, periodFunctional_apply, periodFunctional_apply] at h
  exact sub_eq_zero.mp h

end W863RegisteredStokes
