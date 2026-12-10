import W863TopWeight
import W863TestRestriction
import W863OrdinaryHodge
import W863DeformedSupport

/-! The ordinary homology of a smooth projective support of dimension at most
k maps into the registered diagonal subspace in degree 2k. Tangential
closedness and purity are imposed exactly on the lifts of the registration. -/

namespace W863SmoothSupportPeriods

open OMA.S_wp_hodge_conjecture W863TangentFactorization W863SimplexInterior
open W863CoordinateExterior W863SmoothFacePeriod W863SingularClasses
open W863OrdinaryPeriods W863OrdinaryHodge W863HomologyImage W863SingularInclusion
open W863DeformedSupport MeasureTheory Set Filter
open scoped Topology BigOperators

variable {n d h k : ℕ} {X Y : Set (HSpace n)} {ω : AmbientForm (HSpace n) (2*k)}

theorem on_param {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (hY : SmoothProj n h Y) (dim : h ≤ k) (ht : OffDiagonalTest Y h k ω)
    {G : P → HSpace n} {x : P} (hd : DifferentiableAt ℝ G x)
    (inside : ∀ᶠ y in 𝓝 x, G y ∈ Y) (v : Fin (2*k) → P) :
    ω (G x) (fun i => fderiv ℝ G x (v i)) = 0 := by
  obtain ⟨U, z, p, lift, hp, point, D, factor⟩ := chart_factor hY hd inside
  obtain ⟨a, b, _, unequal, law⟩ := ht.2
  let T := fderiv ℝ (fun t => projPt (z t)) p
  let A := (ω (projPt (z p))).compContinuousLinearMap T
  have zero : A = 0 := W863TopWeight.vanishes A dim unequal (law U z lift p hp).2
  rw [factor, ← point]
  exact congrArg (fun L : HChartSpace h [⋀^Fin (2*k)]→L[ℝ] ℂ => L (fun i => D (v i))) zero

theorem simplex_zero (hY : SmoothProj n h Y) (dim : h ≤ k) (ht : OffDiagonalTest Y h k ω)
    (s : Simplex (2*k) (HSpace n)) (inside : ∀ t, s t ∈ Y) (smooth : IsSmoothSimplex s) :
    simplexPeriod ω s = 0 := by
  obtain ⟨g, hg, agree⟩ := smooth
  let S := OMA.S_wp_hodge_conjecture.stdSimplex (2*k)
  let f := fun u => ω (g u) (fun i => fderiv ℝ g u (axis i))
  have ae : interior S =ᵐ[volume] S :=
    interior_ae_eq_of_null_frontier ((convex_domain (2*k)).addHaar_frontier volume)
  calc
    simplexPeriod ω s = ∫ u in S, f u := eval_extension _ s ⟨g, hg, agree⟩ g agree
    _ = ∫ u in interior S, f u := setIntegral_congr_set ae.symm
    _ = ∫ _u in interior S, (0 : ℂ) := by
      apply setIntegral_congr_fun isOpen_interior.measurableSet
      intro u hu
      refine on_param hY dim ht ((hg 1).differentiable one_ne_zero u) ?_ axis
      filter_upwards [mem_interior_iff_mem_nhds.mp hu] with y hy
      have e := agree (bary y hy)
      change g (affine (bary y hy)) = s (bary y hy) at e
      rw [affine_bary] at e
      rw [e]
      apply inside
    _ = 0 := by simp

theorem period_zero (hY : SmoothProj n h Y) (dim : h ≤ k) (ht : OffDiagonalTest Y h k ω)
    (c : Chain (2*k) (HSpace n)) (inside : ChainIn Y c) (smooth : IsSmoothChain c) :
    period ω c = 0 := by
  classical
  unfold period Finsupp.sum
  apply Finset.sum_eq_zero
  intro s hs
  have ne := Finsupp.mem_support_iff.mp hs
  change (c s : ℂ) * simplexPeriod ω s = 0
  rw [simplex_zero hY dim ht s (inside s ne) (smooth s ne), mul_zero]

theorem inclusion_le_diagonal (hX : SmoothProj n d X) (hY : SmoothProj n h Y)
    (subset : Y ⊆ X) (small_dim : h ≤ k) (hk : k ≤ d) :
    LinearMap.range (homologyInclusion (2*k) subset).hom ≤ diagonal hX k := by
  rintro q ⟨u, rfl⟩
  obtain ⟨c, inside, smooth, cycle, rfl⟩ := exists_smooth_representative hY (2*k) u
  have hx : ChainIn X c := chainIn_mono subset inside
  change homologyInclusion (2*k) subset (supportedClass (2*k) Y c inside cycle) ∈ diagonal hX k
  rw [supportedClass_subset subset _ c inside hx cycle]
  apply (supportedClass_mem_diagonal_iff hX k c hx smooth cycle).mpr
  intro ω test
  exact period_zero hY small_dim (W863TestRestriction.restrict subset (small_dim.trans hk) test) c inside smooth

theorem support_mono {Y : Set (HSpace n)} (dim : h ≤ k) (small : SmallSupport n h Y) :
    SmallSupport n k Y := by
  obtain ⟨alg, L, detect⟩ := small
  let index : Fin (k+1) → Fin (h+1) := fun i => if hi : i.val < h+1 then ⟨i.val, hi⟩ else 0
  refine ⟨alg, fun i => L (index i), fun z nz hz => ?_⟩
  obtain ⟨i, hi⟩ := detect z nz hz
  let j : Fin (k+1) := i.castLE (Nat.succ_le_succ dim)
  have hj : j.val < h+1 := i.isLt
  have e : index j = i := by
    dsimp only [index]
    rw [dif_pos hj]
    rfl
  refine ⟨j, ?_⟩
  change ∑ l, L (index j) l * z l ≠ 0
  rw [e]
  exact hi

/-- Such a support supplies genuine algebraic classes satisfying all the period
tests. This construction applies to each smooth support separately. -/
theorem inclusion_le (hX : SmoothProj n d X) (hY : SmoothProj n h Y)
    (subset : Y ⊆ X) (small_dim : h ≤ k) (hk : k ≤ d) :
    LinearMap.range (homologyInclusion (2*k) subset).hom ≤
      W863HomologySeparation.carried k X ⊓ diagonal hX k := by
  refine le_inf ?_ (inclusion_le_diagonal hX hY subset small_dim hk)
  rintro q ⟨u, rfl⟩
  apply (W863HomologySeparation.mem_carried k X _).mpr
  exact ⟨Y, subset, support_mono small_dim (OMA.R_wp_hodge_conjecture_R1.smoothProj_smallSupport n h Y hY),
    u, rfl⟩

end W863SmoothSupportPeriods
