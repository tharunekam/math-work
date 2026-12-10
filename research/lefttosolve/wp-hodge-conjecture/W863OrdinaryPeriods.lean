import W863GlobalSmoothing
import W863SmoothPeriods

/-! The registered off-diagonal tests act on ordinary rational singular
homology. The value on smooth supported representatives characterizes each
functional without choosing any particular representative. -/

namespace W863OrdinaryPeriods

open OMA.S_wp_hodge_conjecture W863SingularClasses W863SmoothSupport
open W863SmoothComparison W863SmoothPeriods W863HomologyImage

variable {n d k : ℕ} {X : Set (HSpace n)} {ω : AmbientForm (HSpace n) (2*k)}

noncomputable def ordinaryPeriod (hX : SmoothProj n d X) (ht : OffDiagonalTest X d k ω) :
    rationalHomology (2*k) X →ₗ[ℚ] ℂ :=
  (smoothPeriod hX ht).comp (W863GlobalSmoothing.equivalence hX (2*k)).symm.toLinearMap

theorem ordinaryPeriod_comparison (hX : SmoothProj n d X) (ht : OffDiagonalTest X d k ω)
    (q : SmoothHomology (2*k) X) :
    ordinaryPeriod hX ht (comparison (2*k) X q) = smoothPeriod hX ht q := by
  change smoothPeriod hX ht ((W863GlobalSmoothing.equivalence hX (2*k)).symm
    ((W863GlobalSmoothing.equivalence hX (2*k)) q)) = _
  rw [LinearEquiv.symm_apply_apply]

theorem ordinaryPeriod_supportedClass (hX : SmoothProj n d X) (ht : OffDiagonalTest X d k ω)
    (c : Chain (2*k) (HSpace n)) (hx : ChainIn X c) (hs : IsSmoothChain c) (hc : IsCycle c) :
    ordinaryPeriod hX ht (supportedClass (2*k) X c hx hc) = period ω c := by
  let z : smoothCycles (2*k) X := ⟨c, (mem_smoothCycles _ X c).mpr ⟨⟨hx, hs⟩, hc⟩⟩
  have eqn : comparison (2*k) X ((smoothBoundaries (2*k) X).mkQ z) =
      supportedClass (2*k) X c hx hc :=
    (comparison_mk _ X z).trans (cycleToHomology_eq_supportedClass _ X z)
  rw [← eqn, ordinaryPeriod_comparison]
  exact smoothPeriod_mk hX ht z

/-- Uniqueness is on all of ordinary homology, including when that space is
infinite-dimensional. -/
theorem ordinaryPeriod_unique (hX : SmoothProj n d X) (ht : OffDiagonalTest X d k ω)
    (P : rationalHomology (2*k) X →ₗ[ℚ] ℂ)
    (eval : ∀ (c : Chain (2*k) (HSpace n)) (hx : ChainIn X c) (_hs : IsSmoothChain c)
      (hc : IsCycle c), P (supportedClass (2*k) X c hx hc) = period ω c) :
    P = ordinaryPeriod hX ht := by
  apply LinearMap.ext
  intro q
  obtain ⟨u, rfl⟩ := (W863GlobalSmoothing.equivalence hX (2*k)).surjective q
  obtain ⟨z, rfl⟩ := (smoothBoundaries (2*k) X).mkQ_surjective u
  obtain ⟨⟨hx, hs⟩, hc⟩ := (mem_smoothCycles _ X z.val).mp z.property
  have eqn : comparison (2*k) X ((smoothBoundaries (2*k) X).mkQ z) =
      supportedClass (2*k) X z.val hx hc :=
    (comparison_mk _ X z).trans (cycleToHomology_eq_supportedClass _ X z)
  change P (comparison (2*k) X ((smoothBoundaries (2*k) X).mkQ z)) =
    ordinaryPeriod hX ht (comparison (2*k) X ((smoothBoundaries (2*k) X).mkQ z))
  rw [eqn]
  exact (eval z.val hx hs hc).trans (ordinaryPeriod_supportedClass hX ht z.val hx hs hc).symm

end W863OrdinaryPeriods
