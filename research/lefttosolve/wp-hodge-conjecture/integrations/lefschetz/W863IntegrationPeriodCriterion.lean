import W863ClosedIntegrationLinear
import W863SmoothPeriodInterpolation

/-! Surjectivity of integration on a family of closed forms is equivalent
to realizing arbitrary periods on a smooth rational homology basis.
This is a reduction of the surjectivity problem, not its solution. -/
noncomputable section

namespace W863IntegrationPeriodCriterion

open OMA.S_wp_hodge_conjecture W863CoordinateExterior W863OrdinaryHodge
open W863SingularClasses W863HomologyImage AlgebraicTopology.Singular
open scoped ContDiff

variable {n d k : ℕ} {X : Set (HSpace n)} {ι : Type*}

/-- Realizing every period vector on a rational basis is precisely the
surjectivity obligation for a complex-linear family of closed forms. -/
theorem exists_period_surjectivity_iff (hX : SmoothProj n d X)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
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
        Function.Surjective (fun (v : V) (i : ι) => period (F v) (C i))) := by
  obtain ⟨C, inside, cycles, hs, hb, interp⟩ :=
    W863SmoothPeriodInterpolation.exists_smooth_period_interpolation hX b
  obtain ⟨L, hL⟩ :=
    W863ClosedIntegrationLinear.exists_linear_integration hX F smooth closed
  have eval (v : V) (i : ι) :
      cohomologyEquivDualHomology ℂ (TopCat.of X) (2*k) (L v)
        (qToCHomology (TopCat.of X) (2*k)
          (supportedClass (2*k) X (C i) (inside i) (cycles i))) =
        period (F v) (C i) :=
    hL v (C i) (inside i) (hs i) (cycles i)
  refine ⟨C, inside, cycles, L, hs, hb, eval, ?_⟩
  constructor
  · intro surj p
    obtain ⟨u, hu, _⟩ := interp p
    obtain ⟨v, hv⟩ := surj u
    refine ⟨v, ?_⟩
    funext i
    exact (eval v i).symm.trans (by rw [hv]; exact hu i)
  · intro surj u
    let p : ι → ℂ := fun i =>
      cohomologyEquivDualHomology ℂ (TopCat.of X) (2*k) u
        (qToCHomology (TopCat.of X) (2*k)
          (supportedClass (2*k) X (C i) (inside i) (cycles i)))
    obtain ⟨v, hv⟩ := surj p
    obtain ⟨a, ha, unique⟩ := interp p
    have hLv : L v = a := unique (L v) (fun i =>
      (eval v i).trans (congrFun hv i))
    have hu : u = a := unique u (fun _ => rfl)
    exact ⟨v, hLv.trans hu.symm⟩

end W863IntegrationPeriodCriterion
