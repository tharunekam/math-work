import W863ExactFormPeriods

/-! Exact tangent-trace perturbations of smooth forms do not change their
ordinary singular integration class. No converse or Hodge comparison. -/
noncomputable section

namespace W863ExactTraceComparison

open OMA.S_wp_hodge_conjecture W863CoordinateExterior
open W863SingularClasses W863HomologyImage AlgebraicTopology.Singular
open W863TangentTracePeriods W863IntrinsicLinearity W863ExactFormPeriods
open scoped ContDiff

variable {n d j : ℕ} {X : Set (HSpace n)}

/-- Two represented smooth forms differing by an exact form on every
registered holomorphic tangent lift have the same singular class.
The ambient difference itself need not be exact off the variety. -/
theorem eq_of_exact_trace (hX : SmoothProj n d X)
    (form other : AmbientForm (HSpace n) (j+1))
    (hform : ContDiff ℝ 1 form) (hother : ContDiff ℝ 1 other)
    (primitive : AmbientForm (HSpace n) j)
    (hprimitive : ContDiff ℝ 1 primitive)
    (trace : SameTrace (d := d) X (form - other) (extDeriv primitive))
    (a b : Cohomology ℂ (TopCat.of X) (j+1))
    (ha : ∀ (c : Chain (j+1) (HSpace n)) (hx : ChainIn X c),
      IsSmoothChain c → ∀ hz : IsCycle c,
        cohomologyEquivDualHomology ℂ (TopCat.of X) (j+1) a
          (qToCHomology (TopCat.of X) (j+1) (supportedClass (j+1) X c hx hz)) =
        period form c)
    (hb : ∀ (c : Chain (j+1) (HSpace n)) (hx : ChainIn X c),
      IsSmoothChain c → ∀ hz : IsCycle c,
        cohomologyEquivDualHomology ℂ (TopCat.of X) (j+1) b
          (qToCHomology (TopCat.of X) (j+1) (supportedClass (j+1) X c hx hz)) =
        period other c) : a = b := by
  apply W863DonorPeriods.eq_of_eval_eq
  intro z
  obtain ⟨c, hx, hs, hz, hclass⟩ :=
    W863OrdinaryHodge.exists_smooth_representative hX (j+1) z
  rw [← hclass, ha c hx hs hz, hb c hx hs hz]
  have hneg : ContDiff ℝ 1 ((-1 : ℂ) • other) := by
    change ContDiff ℝ 1 (fun x => (-1 : ℂ) • other x)
    exact hother.const_smul (-1 : ℂ)
  have tr : SameTrace (d := d) X (form + (-1 : ℂ) • other)
      (extDeriv primitive) := by
    intro U z hz' p hp v
    let w := fun i => fderiv ℝ (fun t => projPt (z t)) p (v i)
    have ht := trace U z hz' p hp v
    change form (projPt (z p)) w - other (projPt (z p)) w =
      extDeriv primitive (projPt (z p)) w at ht
    change form (projPt (z p)) w + (-1 : ℂ) * other (projPt (z p)) w =
      extDeriv primitive (projPt (z p)) w
    rw [neg_one_mul, ← sub_eq_add_neg]
    exact ht
  have hp := W863TangentTracePeriods.period_eq hX tr c hx hs
  rw [period_add _ _ hform hneg c hs, period_smul _ _ c hs,
    exact_period_zero primitive hprimitive c hs hz] at hp
  apply sub_eq_zero.mp
  simpa only [neg_one_mul, ← sub_eq_add_neg] using hp

end W863ExactTraceComparison
