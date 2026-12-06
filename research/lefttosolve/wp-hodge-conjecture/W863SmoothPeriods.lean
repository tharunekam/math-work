import W863SmoothComparison
import W863TangentPeriods
import Mathlib.LinearAlgebra.Isomorphisms

/-! An individual registered period descends to smooth supported homology.
Its further descent to the represented subspace of ordinary rational homology
has an exact kernel criterion. This does not assume a general smoothing theorem. -/

namespace W863SmoothPeriods

open OMA.S_wp_hodge_conjecture
open W863SmoothSupport W863SmoothComparison W863Periods W863TangentPeriods

noncomputable def cyclePeriod {n j : ℕ} (X : Set (HSpace n)) (ω : AmbientForm (HSpace n) j) :
    smoothCycles j X →ₗ[ℚ] ℂ :=
  (periodFunctional ω).comp (smoothCycles j X).subtype

theorem cyclePeriod_apply {n j : ℕ} (X : Set (HSpace n)) (ω : AmbientForm (HSpace n) j)
    (c : smoothCycles j X) : cyclePeriod X ω c = period ω c.val :=
  periodFunctional_apply ω c.val

variable {n d k : ℕ} {X : Set (HSpace n)} {ω : AmbientForm (HSpace n) (2*k)}

theorem boundaries_le_period_ker (hX : SmoothProj n d X) (ht : OffDiagonalTest X d k ω) :
    smoothBoundaries (2*k) X ≤ LinearMap.ker (cyclePeriod X ω) := by
  intro c hc
  obtain ⟨b, hx, hs, hb⟩ := (mem_smoothBoundaries _ X c).mp hc
  change cyclePeriod X ω c = 0
  rw [cyclePeriod_apply, ← hb]
  exact smooth_boundary_zero hX ht b hx hs

/-- This factor always exists for a registered off-diagonal test on a smooth
projective X: Stokes is needed only for smooth supported fillings. -/
noncomputable def smoothPeriod (hX : SmoothProj n d X) (ht : OffDiagonalTest X d k ω) :
    SmoothHomology (2*k) X →ₗ[ℚ] ℂ :=
  (smoothBoundaries (2*k) X).liftQ (cyclePeriod X ω) (boundaries_le_period_ker hX ht)

theorem smoothPeriod_mk (hX : SmoothProj n d X) (ht : OffDiagonalTest X d k ω)
    (c : smoothCycles (2*k) X) :
    smoothPeriod hX ht ((smoothBoundaries (2*k) X).mkQ c) = period ω c.val :=
  cyclePeriod_apply X ω c

/-- Descent to the range of a linear map needs exactly annihilation of its
kernel; uniqueness is on that range, without choosing an extension off it. -/
theorem existsUnique_range_factor_iff {A B : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] (f : A →ₗ[ℚ] B) (p : A →ₗ[ℚ] ℂ) :
    (∃! q : LinearMap.range f →ₗ[ℚ] ℂ, q.comp f.rangeRestrict = p) ↔
      LinearMap.ker f ≤ LinearMap.ker p := by
  constructor
  · rintro ⟨q, he, _⟩ x hx
    have hz : f.rangeRestrict x = 0 := Subtype.ext hx
    change p x = 0
    calc
      _ = q (f.rangeRestrict x) := (DFunLike.congr_fun he x).symm
      _ = _ := by rw [hz, map_zero]
  · intro h
    let q := ((LinearMap.ker f).liftQ p h).comp f.quotKerEquivRange.symm.toLinearMap
    have eval (v : A) : q (f.rangeRestrict v) = p v := by
      change (LinearMap.ker f).liftQ p h (f.quotKerEquivRange.symm ⟨f v, _⟩) = p v
      exact congrArg ((LinearMap.ker f).liftQ p h) (f.quotKerEquivRange_symm_apply_image v _)
    refine ⟨q, LinearMap.ext eval, ?_⟩
    intro q' hq
    apply LinearMap.ext
    intro y
    obtain ⟨v, hv⟩ := y.property
    have hy : f.rangeRestrict v = y := Subtype.ext hv
    rw [← hy]
    exact (DFunLike.congr_fun hq v).trans (eval v).symm

/-- Exact obstruction to descending this period further: it must vanish on
every smooth supported cycle which bounds by a continuous chain in X. -/
theorem kernel_iff_continuous_fill (hX : SmoothProj n d X) (ht : OffDiagonalTest X d k ω) :
    LinearMap.ker (comparison (2*k) X) ≤ LinearMap.ker (smoothPeriod hX ht) ↔
      ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
        (∃ b : Chain (2*k+1) (HSpace n), ChainIn X b ∧ boundary (2*k) b = c) →
        period ω c = 0 := by
  constructor
  · intro h c hx hs hc fill
    let z : smoothCycles (2*k) X := ⟨c, (mem_smoothCycles _ X c).mpr ⟨⟨hx, hs⟩, hc⟩⟩
    have hz : (smoothBoundaries (2*k) X).mkQ z ∈ LinearMap.ker (comparison (2*k) X) :=
      (comparison_mk _ X z).trans ((cycleToHomology_zero_iff _ X z).mpr fill)
    exact (smoothPeriod_mk hX ht z).symm.trans (h hz)
  · intro vanish q hq
    obtain ⟨c, rfl⟩ := (smoothBoundaries (2*k) X).mkQ_surjective q
    obtain ⟨⟨hx, hs⟩, hc⟩ := (mem_smoothCycles _ X c.val).mp c.property
    have hzero : cycleToHomology (2*k) X c = 0 := (comparison_mk _ X c).symm.trans hq
    exact (smoothPeriod_mk hX ht c).trans
      (vanish c.val hx hs hc ((cycleToHomology_zero_iff _ X c).mp hzero))

/-- The range is the subspace of genuine H_{2k}(X;ℚ) represented by smooth
supported cycles. No assertion of surjectivity onto full homology is made. -/
theorem image_period_iff (hX : SmoothProj n d X) (ht : OffDiagonalTest X d k ω) :
    (∃! q : LinearMap.range (comparison (2*k) X) →ₗ[ℚ] ℂ,
      q.comp (comparison (2*k) X).rangeRestrict = smoothPeriod hX ht) ↔
      ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
        (∃ b : Chain (2*k+1) (HSpace n), ChainIn X b ∧ boundary (2*k) b = c) →
        period ω c = 0 :=
  (existsUnique_range_factor_iff _ _).trans (kernel_iff_continuous_fill hX ht)

theorem image_period_of_injective (hX : SmoothProj n d X) (ht : OffDiagonalTest X d k ω)
    (inj : Function.Injective (comparison (2*k) X)) :
    ∃! q : LinearMap.range (comparison (2*k) X) →ₗ[ℚ] ℂ,
      q.comp (comparison (2*k) X).rangeRestrict = smoothPeriod hX ht := by
  apply (existsUnique_range_factor_iff _ _).mpr
  rw [LinearMap.ker_eq_bot.mpr inj]
  exact bot_le

end W863SmoothPeriods
