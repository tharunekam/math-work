import W863HomologyImage
import W863LinearPlanes
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

/-! A deformation of a support neighborhood into a small subset gives a
registered representative on that subset and a bounding chain in the actual
ambient variety. The argument uses Mathlib's homotopy invariance of ordinary
singular homology; no smoothness or Stokes theorem is required. -/

namespace W863DeformedSupport

open CategoryTheory
open OMA.S_wp_hodge_conjecture W863LinearPlanes W863SingularChains
open W863SingularClasses W863HomologyImage W863IntrinsicSupport W863SubtypeChains
open W863SingularInclusion

variable {E : Type} [TopologicalSpace E] {U Y X : Set E}

theorem chainIn_mono {j : ℕ} (h : U ⊆ X) {c : Chain j E} (hc : ChainIn U c) : ChainIn X c :=
  fun s hs t => h (hc s hs t)

theorem lift_subset (h : U ⊆ X) (j : ℕ) (c : Chain j E) (hU : ChainIn U c) (hX : ChainIn X c) :
    subsetChains j h (liftChain j U c hU) = liftChain j X c hX := by
  apply includeChains_injective j X
  rw [include_subsetChains, include_liftChain, include_liftChain]

private theorem class_congr {j : ℕ} {u v : Chain j E} (e : u = v) (hu : IsCycle u) (hv : IsCycle v) :
    singularClass j u hu = singularClass j v hv := by
  cases e
  rfl

theorem supportedClass_subset (h : U ⊆ X) (j : ℕ) (c : Chain j E)
    (hU : ChainIn U c) (hX : ChainIn X c) (hc : IsCycle c) :
    homologyInclusion j h (supportedClass j U c hU hc) = supportedClass j X c hX hc :=
  (singularClass_inclusion h j _ (isCycle_liftChain j U c hU hc)).trans
    (class_congr (lift_subset h j c hU hX) _ _)

/-- The homotopy from the inclusion to a factored map gives the same factorization
on the genuine singular-homology morphisms, in every degree. -/
theorem inclusion_factors (hUX : U ⊆ X) (hYX : Y ⊆ X) (r : C(U, Y))
    (H : ContinuousMap.Homotopic (ContinuousMap.inclusion hUX) ((ContinuousMap.inclusion hYX).comp r))
    (j : ℕ) :
    homologyInclusion j hUX =
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) j).obj coefficients).map
        (TopCat.ofHom r) ≫ homologyInclusion j hYX := by
  obtain ⟨ht⟩ := H
  let F := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) j).obj coefficients
  have ht' : TopCat.Homotopy (inclusion hUX) (TopCat.ofHom r ≫ inclusion hYX) := ht
  have he : F.map (inclusion hUX) = F.map (TopCat.ofHom r ≫ inclusion hYX) :=
    ht'.congr_homologyMap_singularChainComplexFunctor coefficients j
  exact he.trans (F.map_comp _ _)

/-- Every registered ambient cycle supported in U is homologous inside X to a cycle
supported in Y. U need not be open once the homotopy has been constructed. -/
theorem representative_of_homotopy (hUX : U ⊆ X) (hYX : Y ⊆ X) (r : C(U, Y))
    (H : ContinuousMap.Homotopic (ContinuousMap.inclusion hUX) ((ContinuousMap.inclusion hYX).comp r))
    (j : ℕ) (c : Chain j E) (hU : ChainIn U c) (hc : IsCycle c) :
    ∃ a : Chain j E, ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (j + 1) E, ChainIn X b ∧ boundary j b = c - a := by
  let hX := chainIn_mono hUX hU
  apply (fixed_support_iff hYX j c hX hc).mpr
  let F := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) j).obj coefficients
  refine ⟨F.map (TopCat.ofHom r) (supportedClass j U c hU hc), ?_⟩
  have h := ConcreteCategory.congr_hom (inclusion_factors hUX hYX r H j) (supportedClass j U c hU hc)
  exact h.symm.trans (supportedClass_subset hUX j c hU hX hc)

/-- Projecting a cycle off a center onto a linear plane of rank at most k+1
satisfies the exact right-hand side of the registered Hodge problem. -/
theorem linear_plane_conclusion {n k : ℕ} {U X : Set (HSpace n)}
    (W : Submodule ℂ (Coordinates n)) (hr : Module.finrank ℂ W ≤ k + 1)
    (hUX : U ⊆ X) (hYX : projectivize W ⊆ X) (r : C(U, projectivize W))
    (H : ContinuousMap.Homotopic (ContinuousMap.inclusion hUX) ((ContinuousMap.inclusion hYX).comp r))
    (c : Chain (2 * k) (HSpace n)) (hU : ChainIn U c) (hc : IsCycle c) :
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
      ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a :=
  ⟨projectivize W, hYX, small_of_rank_le W hr,
    representative_of_homotopy hUX hYX r H (2 * k) c hU hc⟩

end W863DeformedSupport
