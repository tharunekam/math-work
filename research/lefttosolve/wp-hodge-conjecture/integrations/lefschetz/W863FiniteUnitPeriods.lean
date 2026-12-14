import W863IntegrationPeriodCriterion

/-! For a finite rational homology basis, realizing its individual unit period
vectors suffices for integration surjectivity. This does not construct the
unit-period forms or prove the existence of a finite basis. -/
noncomputable section

namespace W863FiniteUnitPeriods

open OMA.S_wp_hodge_conjecture W863CoordinateExterior W863OrdinaryHodge
open W863SingularClasses W863HomologyImage AlgebraicTopology.Singular
open W863IntrinsicLinearity
open scoped ContDiff BigOperators

variable {n d k : ℕ} {X : Set (HSpace n)} {ι : Type*}

/-- A finite list of dual period realizations is equivalent to integration
surjectivity for a complex-linear family of smooth tangent-closed forms. -/
theorem exists_unit_period_criterion (hX : SmoothProj n d X)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Fintype ι] [DecidableEq ι]
    (F : V →ₗ[ℂ] AmbientForm (HSpace n) (2*k))
    (smooth : ∀ v, ContDiff ℝ 1 (F v))
    (closed : ∀ (v : V) (U : Set (HChartSpace d))
      (z : HChartSpace d → Fin (n+1) → ℂ),
      HolLiftInto X U z → ∀ q ∈ U, ∀ w : Fin (2*k+1) → HChartSpace d,
        extDeriv (F v) (projPt (z q))
          (fun i => fderiv ℝ (fun t => projPt (z t)) q (w i)) = 0)
    (b : Module.Basis ι ℚ (rationalHomology (2*k) X)) :
    ∃ (C : ι → Chain (2*k) (HSpace n)) (inside : ∀ i, ChainIn X (C i))
      (cycles : ∀ i, IsCycle (C i))
      (L : V →ₗ[ℂ] Cohomology ℂ (TopCat.of X) (2*k)),
      (∀ i, IsSmoothChain (C i)) ∧
      (∀ i, supportedClass (2*k) X (C i) (inside i) (cycles i) = b i) ∧
      (∀ v i, cohomologyEquivDualHomology ℂ (TopCat.of X) (2*k) (L v)
        (qToCHomology (TopCat.of X) (2*k)
          (supportedClass (2*k) X (C i) (inside i) (cycles i))) =
        period (F v) (C i)) ∧
      (Function.Surjective L ↔
        ∀ i : ι, ∃ v : V, ∀ j : ι,
          period (F v) (C j) = if i = j then 1 else 0) := by
  obtain ⟨C, inside, cycles, L, hs, hb, eval, criterion⟩ :=
    W863IntegrationPeriodCriterion.exists_period_surjectivity_iff hX F smooth closed b
  let P : V →ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun v i => period (F v) (C i)
      map_add' := by
        intro v w
        funext i
        exact (congrArg (fun f : AmbientForm (HSpace n) (2*k) => period f (C i))
          (F.map_add v w)).trans
          (period_add (F v) (F w) (smooth v) (smooth w) (C i) (hs i))
      map_smul' := by
        intro t v
        funext i
        exact (congrArg (fun f : AmbientForm (HSpace n) (2*k) => period f (C i))
          (F.map_smul t v)).trans
          (period_smul t (F v) (C i) (hs i)) }
  refine ⟨C, inside, cycles, L, hs, hb, eval, ?_⟩
  constructor
  · intro surj i
    obtain ⟨v, hv⟩ := criterion.mp surj (fun j => if i = j then 1 else 0)
    exact ⟨v, fun j => congrFun hv j⟩
  · intro unit
    apply criterion.mpr
    intro p
    let v : ι → V := fun i => Classical.choose (unit i)
    have hv (i j : ι) : P (v i) j = if i = j then 1 else 0 :=
      Classical.choose_spec (unit i) j
    refine ⟨∑ i, p i • v i, ?_⟩
    funext j
    calc
      period (F (∑ i, p i • v i)) (C j) =
          P (∑ i, p i • v i) j := rfl
      _ = ∑ i, p i * (if i = j then 1 else 0) := by
        simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, hv, smul_eq_mul]
      _ = p j := by
        simp

end W863FiniteUnitPeriods
