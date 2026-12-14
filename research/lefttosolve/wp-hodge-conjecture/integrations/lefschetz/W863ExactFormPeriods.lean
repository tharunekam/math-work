import W863ClosedFormPeriods

/-! Exact ambient forms have zero smooth supported periods by Stokes.
This is a kernel statement for the integration construction, not a converse
or a de Rham isomorphism. -/
noncomputable section

namespace W863ExactFormPeriods

open OMA.S_wp_hodge_conjecture W863CoordinateExterior W863RegisteredStokes
open W863Periods W863SingularClasses W863HomologyImage AlgebraicTopology.Singular
open scoped ContDiff

variable {n d j : ℕ} {X : Set (HSpace n)}

/-- Exact forms integrate to zero on every smooth cycle, in positive degree. -/
theorem exact_period_zero (primitive : AmbientForm (HSpace n) j)
    (hprimitive : ContDiff ℝ 1 primitive)
    (c : Chain (j+1) (HSpace n)) (hs : IsSmoothChain c) (hz : IsCycle c) :
    period (extDeriv primitive) c = 0 := by
  change boundary j c = 0 at hz
  rw [← boundary_stokes primitive hprimitive c hs, hz, ← periodFunctional_apply, map_zero]

/-- Every ordinary singular class representing the periods of an exact
ambient form must vanish. Only smooth representative existence and Stokes
are needed, not surjectivity of the integration construction. -/
theorem class_eq_zero (hX : SmoothProj n d X)
    (primitive : AmbientForm (HSpace n) j) (hprimitive : ContDiff ℝ 1 primitive)
    (a : Cohomology ℂ (TopCat.of X) (j+1))
    (ha : ∀ (c : Chain (j+1) (HSpace n)) (hx : ChainIn X c),
      IsSmoothChain c → ∀ hz : IsCycle c,
        cohomologyEquivDualHomology ℂ (TopCat.of X) (j+1) a
          (qToCHomology (TopCat.of X) (j+1) (supportedClass (j+1) X c hx hz)) =
        period (extDeriv primitive) c) : a = 0 := by
  apply W863DonorPeriods.eq_of_eval_eq
  intro z
  obtain ⟨c, hx, hs, hz, hclass⟩ :=
    W863OrdinaryHodge.exists_smooth_representative hX (j+1) z
  rw [← hclass, ha c hx hs hz, exact_period_zero primitive hprimitive c hs hz]
  simp only [map_zero, LinearMap.zero_apply]

end W863ExactFormPeriods
