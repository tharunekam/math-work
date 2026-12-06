import W863SmoothSupport
import W863HomologyImage
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Comparison from smooth supported cycles modulo smooth supported fillings to
ordinary rational singular homology of the actual subspace. Injectivity is
equivalent to the stated relative smoothing property; no smoothing theorem for
arbitrary subsets or manifolds is assumed. -/

namespace W863SmoothComparison

open OMA.S_wp_hodge_conjecture
open W863SmoothSupport W863SupportClasses W863SubtypeChains
open W863SingularHomology W863SingularClasses W863HomologyImage

variable {n : ℕ}

/-- Restrict a smooth supported cycle, linearly, to a chain on the subspace. -/
noncomputable def intrinsic (j : ℕ) (X : Set (HSpace n)) :
    smoothCycles j X →ₗ[ℚ] Chain j X :=
  (subtypeChainEquiv j X).symm.toLinearMap.comp
    ((smoothCycles j X).inclusion (show smoothCycles j X ≤ supportedChains j X
      from fun _ h => h.1.1))

theorem include_intrinsic (j : ℕ) (X : Set (HSpace n)) (c : smoothCycles j X) :
    includeChains j X (intrinsic j X c) = c.val :=
  congrArg Subtype.val ((subtypeChainEquiv j X).apply_symm_apply ⟨c.val, c.property.1.1⟩)

theorem intrinsic_cycle (j : ℕ) (X : Set (HSpace n)) (c : smoothCycles j X) :
    IsCycle (intrinsic j X c) := by
  apply (isCycle_includeChains j X _).mp
  rw [include_intrinsic]
  exact (mem_smoothCycles j X c.val).mp c.property |>.2

/-- This map targets the ordinary singular homology functor of Mathlib, at
the subspace X and the constant rational coefficient object. -/
noncomputable def cycleToHomology (j : ℕ) (X : Set (HSpace n)) :
    smoothCycles j X →ₗ[ℚ] rationalHomology j X :=
  let S := (registeredComplex X).sc j
  let f : smoothCycles j X →ₗ[ℚ] LinearMap.ker S.g.hom :=
    (intrinsic j X).codRestrict _ fun c => (cycle_iff_dFrom j _).mp (intrinsic_cycle j X c)
  (homologyIso j X).inv.hom.comp
    (S.homologyπ.hom.comp (S.moduleCatCyclesIso.inv.hom.comp f))

theorem cycleToHomology_apply (j : ℕ) (X : Set (HSpace n)) (c : smoothCycles j X) :
    cycleToHomology j X c = singularClass j (intrinsic j X c) (intrinsic_cycle j X c) := rfl

theorem cycleToHomology_eq_supportedClass (j : ℕ) (X : Set (HSpace n)) (c : smoothCycles j X) :
    cycleToHomology j X c = supportedClass j X c.val
      ((mem_smoothCycles j X c.val).mp c.property).1.1
      ((mem_smoothCycles j X c.val).mp c.property).2 := by
  have h : intrinsic j X c = liftChain j X c.val
      ((mem_smoothCycles j X c.val).mp c.property).1.1 :=
    includeChains_injective j X ((include_intrinsic j X c).trans (include_liftChain j X _ _).symm)
  simp only [cycleToHomology_apply, supportedClass, h]

/-- Equality in genuine ordinary homology is precisely continuous filling of the
difference inside X, with no regularity imposed on that filling. -/
theorem cycleToHomology_eq_iff (j : ℕ) (X : Set (HSpace n)) (c a : smoothCycles j X) :
    cycleToHomology j X c = cycleToHomology j X a ↔
      ∃ b : Chain (j+1) (HSpace n), ChainIn X b ∧ boundary j b = c.val - a.val := by
  rw [cycleToHomology_apply, cycleToHomology_apply, singularClass_eq_iff]
  constructor
  · rintro ⟨u, hu⟩
    have hs : includeChains (j+1) X u ∈ supportedChains (j+1) X := by
      change includeChains (j+1) X u ∈ Finsupp.supported ℚ ℚ _
      rw [← range_includeChains]
      exact ⟨u, rfl⟩
    refine ⟨includeChains (j+1) X u, (mem_supportedChains X _).mp hs, ?_⟩
    calc
      _ = includeChains j X (boundary j u) := DFunLike.congr_fun (boundary_includeChains j X) u
      _ = _ := by rw [hu, map_sub, include_intrinsic, include_intrinsic]
  · rintro ⟨b, hb, he⟩
    obtain ⟨u, hu, _⟩ := (chainIn_iff_existsUnique (j+1) X b).mp hb
    refine ⟨u, includeChains_injective j X ?_⟩
    calc
      includeChains j X (boundary j u) = boundary j (includeChains (j+1) X u) :=
        (DFunLike.congr_fun (boundary_includeChains j X) u).symm
      _ = c.val - a.val := by rw [hu, he]
      _ = _ := by rw [map_sub, include_intrinsic, include_intrinsic]

theorem cycleToHomology_zero_iff (j : ℕ) (X : Set (HSpace n)) (c : smoothCycles j X) :
    cycleToHomology j X c = 0 ↔
      ∃ b : Chain (j+1) (HSpace n), ChainIn X b ∧ boundary j b = c.val := by
  simpa only [map_zero, Submodule.coe_zero, sub_zero] using
    cycleToHomology_eq_iff j X c 0

theorem smoothBoundaries_le_ker (j : ℕ) (X : Set (HSpace n)) :
    smoothBoundaries j X ≤ LinearMap.ker (cycleToHomology j X) := by
  intro c hc
  obtain ⟨b, hx, _, hb⟩ := (mem_smoothBoundaries j X c).mp hc
  exact (cycleToHomology_zero_iff j X c).mpr ⟨b, hx, hb⟩

noncomputable abbrev SmoothHomology (j : ℕ) (X : Set (HSpace n)) :=
  smoothCycles j X ⧸ smoothBoundaries j X

noncomputable def comparison (j : ℕ) (X : Set (HSpace n)) :
    SmoothHomology j X →ₗ[ℚ] rationalHomology j X :=
  (smoothBoundaries j X).liftQ (cycleToHomology j X) (smoothBoundaries_le_ker j X)

theorem comparison_mk (j : ℕ) (X : Set (HSpace n)) (c : smoothCycles j X) :
    comparison j X ((smoothBoundaries j X).mkQ c) = cycleToHomology j X c := rfl

/-- The obstruction to injectivity is exactly the existence of a smooth
supported cycle that bounds continuously in X but does not bound smoothly
in X. This is a criterion, not an assertion that the obstruction vanishes. -/
theorem comparison_injective_iff (j : ℕ) (X : Set (HSpace n)) :
    Function.Injective (comparison j X) ↔
      ∀ c : Chain j (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
        (∃ b : Chain (j+1) (HSpace n), ChainIn X b ∧ boundary j b = c) →
        ∃ b : Chain (j+1) (HSpace n), ChainIn X b ∧ IsSmoothChain b ∧ boundary j b = c := by
  constructor
  · intro inj c hx hs hz continuousFill
    let z : smoothCycles j X := ⟨c, (mem_smoothCycles j X c).mpr ⟨⟨hx, hs⟩, hz⟩⟩
    have hc : cycleToHomology j X z = 0 := (cycleToHomology_zero_iff j X z).mpr continuousFill
    have hq : (smoothBoundaries j X).mkQ z = 0 :=
      inj ((comparison_mk j X z).trans (hc.trans (map_zero (comparison j X)).symm))
    exact (mem_smoothBoundaries j X z).mp ((Submodule.Quotient.mk_eq_zero _).mp hq)
  · intro fill
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.ker_liftQ_eq_bot
    intro z hz
    obtain ⟨⟨hx, hs⟩, hc⟩ := (mem_smoothCycles j X z.val).mp z.property
    exact (mem_smoothBoundaries j X z).mpr
      (fill z.val hx hs hc ((cycleToHomology_zero_iff j X z).mp hz))

end W863SmoothComparison
