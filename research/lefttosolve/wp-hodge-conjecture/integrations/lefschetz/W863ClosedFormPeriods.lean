import W863SmoothPeriodInterpolation

/-! Stokes and ordinary singular cohomology for arbitrary tangent-closed
forms, without a fixed rotation character or even degree. This constructs
the integration class, not the de Rham isomorphism or a harmonic representative. -/
noncomputable section

namespace W863ClosedFormPeriods

open OMA.S_wp_hodge_conjecture W863TangentFactorization W863RegisteredStokes
open W863SmoothFacePeriod W863SimplexInterior W863CoordinateExterior
open W863SmoothSupport W863SmoothComparison W863SmoothPeriods
open W863SingularClasses W863HomologyImage AlgebraicTopology.Singular
open MeasureTheory Set Filter
open scoped Topology ContDiff

local notation "Δᵃ" => OMA.S_wp_hodge_conjecture.stdSimplex

variable {n d j : ℕ} {X : Set (HSpace n)}
  {form : AmbientForm (HSpace n) j}

/-- Closedness on the registered holomorphic tangent spaces, with no weight
restriction, suffices for Stokes to kill smooth supported boundaries. -/
theorem boundary_zero (hX : SmoothProj n d X) (hform : ContDiff ℝ 1 form)
    (closed : ∀ (U : Set (HChartSpace d)) (z : HChartSpace d → Fin (n+1) → ℂ),
      HolLiftInto X U z → ∀ p ∈ U, ∀ v : Fin (j+1) → HChartSpace d,
        extDeriv form (projPt (z p))
          (fun i => fderiv ℝ (fun t => projPt (z t)) p (v i)) = 0)
    (b : Chain (j+1) (HSpace n)) (inside : ChainIn X b) (smooth : IsSmoothChain b) :
    period form (boundary j b) = 0 := by
  have simplex_zero (s : Simplex (j+1) (HSpace n))
      (hs : ∀ t, s t ∈ X) (sm : IsSmoothSimplex s) :
      simplexPeriod (extDeriv form) s = 0 := by
    obtain ⟨g, hg, agree⟩ := sm
    let S := Δᵃ (j+1)
    let f := fun u => extDeriv form (g u) (fun i => fderiv ℝ g u (axis i))
    have ae : interior S =ᵐ[volume] S :=
      interior_ae_eq_of_null_frontier ((convex_domain (j+1)).addHaar_frontier volume)
    calc
      simplexPeriod (extDeriv form) s = ∫ u in S, f u :=
        eval_extension _ s ⟨g, hg, agree⟩ g agree
      _ = ∫ u in interior S, f u := setIntegral_congr_set ae.symm
      _ = ∫ _u in interior S, (0 : ℂ) := by
        apply setIntegral_congr_fun isOpen_interior.measurableSet
        intro u hu
        have hin : ∀ᶠ y in 𝓝 u, g y ∈ X := by
          filter_upwards [mem_interior_iff_mem_nhds.mp hu] with y hy
          have he : g y = s (W863SimplexInterior.bary y hy) :=
            (congrArg g (W863SimplexInterior.affine_bary y hy)).symm.trans
              (agree (W863SimplexInterior.bary y hy))
          rw [he]
          exact hs _
        obtain ⟨U, z, p, hlift, hp, he, D, hD⟩ :=
          chart_factor hX ((hg 1).differentiable one_ne_zero u) hin
        change extDeriv form (g u) (fun i => fderiv ℝ g u (axis i)) = 0
        rw [hD, ← he]
        exact closed U z hlift p hp (fun i => D (axis i))
      _ = 0 := by simp
  rw [boundary_stokes form hform b smooth]
  classical
  unfold period Finsupp.sum
  apply Finset.sum_eq_zero
  intro s hs
  have hn := Finsupp.mem_support_iff.mp hs
  change (b s : ℂ) * simplexPeriod (extDeriv form) s = 0
  rw [simplex_zero s (inside s hn) (smooth s hn), mul_zero]

/-- An arbitrary tangent-closed smooth ambient form determines one ordinary
complex singular cohomology class by its actual smooth supported integrals.
No assertion of surjectivity of this construction is made. -/
theorem existsUnique_class (hX : SmoothProj n d X) (hform : ContDiff ℝ 1 form)
    (closed : ∀ (U : Set (HChartSpace d)) (z : HChartSpace d → Fin (n+1) → ℂ),
      HolLiftInto X U z → ∀ p ∈ U, ∀ v : Fin (j+1) → HChartSpace d,
        extDeriv form (projPt (z p))
          (fun i => fderiv ℝ (fun t => projPt (z t)) p (v i)) = 0) :
    ∃! a : Cohomology ℂ (TopCat.of X) j,
      ∀ (c : Chain j (HSpace n)) (hx : ChainIn X c), IsSmoothChain c →
        ∀ hz : IsCycle c, cohomologyEquivDualHomology ℂ (TopCat.of X) j a
          (qToCHomology (TopCat.of X) j (supportedClass j X c hx hz)) = period form c := by
  have hker : smoothBoundaries j X ≤ LinearMap.ker (cyclePeriod X form) := by
    intro c hc
    obtain ⟨b, hx, hs, hb⟩ := (mem_smoothBoundaries _ X c).mp hc
    change cyclePeriod X form c = 0
    rw [cyclePeriod_apply, ← hb]
    exact boundary_zero hX hform closed b hx hs
  let f := ((smoothBoundaries j X).liftQ (cyclePeriod X form) hker).comp
    (W863GlobalSmoothing.equivalence hX j).symm.toLinearMap
  have eval (c : Chain j (HSpace n)) (hx : ChainIn X c)
      (hs : IsSmoothChain c) (hz : IsCycle c) :
      f (supportedClass j X c hx hz) = period form c := by
    let z : smoothCycles j X := ⟨c, (mem_smoothCycles _ X c).mpr ⟨⟨hx, hs⟩, hz⟩⟩
    have eqn : comparison j X ((smoothBoundaries j X).mkQ z) =
        supportedClass j X c hx hz :=
      (comparison_mk _ X z).trans (cycleToHomology_eq_supportedClass _ X z)
    rw [← eqn]
    change (smoothBoundaries j X).liftQ (cyclePeriod X form) hker
      ((W863GlobalSmoothing.equivalence hX j).symm
        ((W863GlobalSmoothing.equivalence hX j) ((smoothBoundaries j X).mkQ z))) = period form c
    rw [LinearEquiv.symm_apply_apply]
    exact cyclePeriod_apply X form z
  let a := W863DonorPeriods.ofFunctional (TopCat.of X) j f
  have ha (c : Chain j (HSpace n)) (hx : ChainIn X c)
      (hs : IsSmoothChain c) (hz : IsCycle c) :
      cohomologyEquivDualHomology ℂ (TopCat.of X) j a
        (qToCHomology (TopCat.of X) j (supportedClass j X c hx hz)) = period form c :=
    (W863DonorPeriods.ofFunctional_apply _ _ f _).trans (eval c hx hs hz)
  refine ⟨a, ha, ?_⟩
  intro a' ha'
  apply W863DonorPeriods.eq_of_eval_eq
  intro z
  obtain ⟨c, hx, hs, hz, hclass⟩ :=
    W863OrdinaryHodge.exists_smooth_representative hX j z
  rw [← hclass]
  exact (ha' c hx hs hz).trans (ha c hx hs hz).symm

end W863ClosedFormPeriods
