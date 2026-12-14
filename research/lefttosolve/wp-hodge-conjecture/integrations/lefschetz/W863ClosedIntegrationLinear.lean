import W863ExactTraceComparison

/-! Integration of a complex-linear family of actual tangent-closed smooth
ambient forms gives a complex-linear map to ordinary singular cohomology.
No de Rham surjectivity or Hodge comparison is asserted. -/
noncomputable section

namespace W863ClosedIntegrationLinear

open OMA.S_wp_hodge_conjecture W863CoordinateExterior
open W863SingularClasses W863HomologyImage AlgebraicTopology.Singular
open W863IntrinsicLinearity
open scoped ContDiff

variable {n d j : ℕ} {X : Set (HSpace n)}

/-- A complex-linear family of smooth tangent-closed ambient forms integrates
linearly into ordinary singular cohomology in arbitrary degree. -/
theorem exists_linear_integration (hX : SmoothProj n d X)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (F : V →ₗ[ℂ] AmbientForm (HSpace n) j)
    (smooth : ∀ v, ContDiff ℝ 1 (F v))
    (closed : ∀ (v : V) (U : Set (HChartSpace d))
      (z : HChartSpace d → Fin (n+1) → ℂ),
      HolLiftInto X U z → ∀ q ∈ U, ∀ w : Fin (j+1) → HChartSpace d,
        extDeriv (F v) (projPt (z q))
          (fun i => fderiv ℝ (fun t => projPt (z t)) q (w i)) = 0) :
    ∃ L : V →ₗ[ℂ] Cohomology ℂ (TopCat.of X) j,
      ∀ (v : V) (c : Chain j (HSpace n)) (hx : ChainIn X c),
        IsSmoothChain c → ∀ hz : IsCycle c,
          cohomologyEquivDualHomology ℂ (TopCat.of X) j (L v)
            (qToCHomology (TopCat.of X) j (supportedClass j X c hx hz)) =
          period (F v) c := by
  let a : V → Cohomology ℂ (TopCat.of X) j := fun v =>
    Classical.choose (W863ClosedFormPeriods.existsUnique_class hX
      (smooth v) (closed v)).exists
  have ha (v : V) (c : Chain j (HSpace n)) (hx : ChainIn X c)
      (hs : IsSmoothChain c) (hz : IsCycle c) :
      cohomologyEquivDualHomology ℂ (TopCat.of X) j (a v)
        (qToCHomology (TopCat.of X) j (supportedClass j X c hx hz)) =
        period (F v) c :=
    Classical.choose_spec (W863ClosedFormPeriods.existsUnique_class hX
      (smooth v) (closed v)).exists c hx hs hz
  refine ⟨{ toFun := a, map_add' := ?_, map_smul' := ?_ }, ?_⟩
  · intro v w
    change a (v + w) = a v + a w
    apply W863DonorPeriods.eq_of_eval_eq
    intro z
    obtain ⟨c, hx, hs, hz, hclass⟩ :=
      W863OrdinaryHodge.exists_smooth_representative hX j z
    rw [← hclass]
    let q : Homology ℚ (TopCat.of X) j := supportedClass j X c hx hz
    let u : Homology ℂ (TopCat.of X) j := qToCHomology (TopCat.of X) j q
    change cohomologyEquivDualHomology ℂ (TopCat.of X) j (a (v + w)) u =
      cohomologyEquivDualHomology ℂ (TopCat.of X) j (a v + a w) u
    rw [map_add, LinearMap.add_apply]
    calc
      _ = period (F (v + w)) c := ha (v + w) c hx hs hz
      _ = period (F v + F w) c :=
        congrArg (fun f : AmbientForm (HSpace n) j => period f c) (F.map_add v w)
      _ = period (F v) c + period (F w) c :=
        period_add (F v) (F w) (smooth v) (smooth w) c hs
      _ = _ := congrArg₂ (· + ·) (ha v c hx hs hz).symm (ha w c hx hs hz).symm
  · intro t v
    change a (t • v) = t • a v
    apply W863DonorPeriods.eq_of_eval_eq
    intro z
    obtain ⟨c, hx, hs, hz, hclass⟩ :=
      W863OrdinaryHodge.exists_smooth_representative hX j z
    rw [← hclass]
    let q : Homology ℚ (TopCat.of X) j := supportedClass j X c hx hz
    let u : Homology ℂ (TopCat.of X) j := qToCHomology (TopCat.of X) j q
    change cohomologyEquivDualHomology ℂ (TopCat.of X) j (a (t • v)) u =
      cohomologyEquivDualHomology ℂ (TopCat.of X) j (t • a v) u
    rw [map_smul, LinearMap.smul_apply]
    calc
      _ = period (F (t • v)) c := ha (t • v) c hx hs hz
      _ = period (t • F v) c :=
        congrArg (fun f : AmbientForm (HSpace n) j => period f c) (F.map_smul t v)
      _ = t • period (F v) c := period_smul t (F v) c hs
      _ = _ := congrArg (fun x : ℂ => t • x) (ha v c hx hs hz).symm
  · exact ha

end W863ClosedIntegrationLinear
