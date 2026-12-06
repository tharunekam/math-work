import W863SingularClasses

/-! Fixed-support characterization using the image of the genuine map on ordinary
rational singular homology, followed by the geometric conclusion exactly as it
occurs in the registered Hodge statement. -/

namespace W863HomologyImage

open OMA.S_wp_hodge_conjecture
open W863SupportClasses W863SubtypeChains W863IntrinsicSupport
open W863SingularInclusion W863SingularClasses

variable {E : Type} [TopologicalSpace E]

theorem intrinsic_iff_mem_image {Y X : Set E} (h : Y ⊆ X) (j : ℕ) (z : Chain j X)
    (hz : IsCycle z) :
    (∃ u : Chain j Y, IsCycle u ∧
      ∃ v : Chain (j + 1) X, boundary j v = z - subsetChains j h u) ↔
    singularClass j z hz ∈ LinearMap.range (homologyInclusion j h).hom := by
  constructor
  · rintro ⟨u, hu, v, hv⟩
    refine ⟨singularClass j u hu, ?_⟩
    change homologyInclusion j h (singularClass j u hu) = singularClass j z hz
    rw [singularClass_inclusion]
    exact ((singularClass_eq_iff j z _ hz (subset_cycle h j u hu)).mpr ⟨v, hv⟩).symm
  · rintro ⟨q, hq⟩
    obtain ⟨u, hu, he⟩ := exists_singularClass j q
    change homologyInclusion j h q = singularClass j z hz at hq
    rw [← he, singularClass_inclusion] at hq
    exact ⟨u, hu, (singularClass_eq_iff j z _ hz (subset_cycle h j u hu)).mp hq.symm⟩

/-- The unique lift to the chains on the subspace containing the support. -/
noncomputable def liftChain (j : ℕ) (X : Set E) (c : Chain j E) (hc : ChainIn X c) :
    Chain j X :=
  Classical.choose ((chainIn_iff_existsUnique j X c).mp hc).exists

theorem include_liftChain (j : ℕ) (X : Set E) (c : Chain j E) (hc : ChainIn X c) :
    includeChains j X (liftChain j X c hc) = c :=
  Classical.choose_spec ((chainIn_iff_existsUnique j X c).mp hc).exists

theorem isCycle_liftChain (j : ℕ) (X : Set E) (c : Chain j E) (hc : ChainIn X c)
    (hcycle : IsCycle c) : IsCycle (liftChain j X c hc) := by
  apply (isCycle_includeChains j X _).mp
  rw [include_liftChain]
  exact hcycle

/-- An ambient registered cycle supported on X has a canonical class in H_j(X;ℚ). -/
noncomputable def supportedClass (j : ℕ) (X : Set E) (c : Chain j E) (hc : ChainIn X c)
    (hcycle : IsCycle c) : rationalHomology j X :=
  singularClass j (liftChain j X c hc) (isCycle_liftChain j X c hc hcycle)

/-- A supported cycle has representatives on the specified Y up to a boundary inside X
if and only if its ordinary singular homology class comes from Y. -/
theorem fixed_support_iff {Y X : Set E} (h : Y ⊆ X) (j : ℕ) (c : Chain j E)
    (hc : ChainIn X c) (hcycle : IsCycle c) :
    (∃ a : Chain j E, ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (j + 1) E, ChainIn X b ∧ boundary j b = c - a) ↔
    supportedClass j X c hc hcycle ∈ LinearMap.range (homologyInclusion j h).hom := by
  rw [representative_iff]
  calc
    _ ↔ (supportedBoundaries j X).mkQ (includeChains j X (liftChain j X c hc)) ∈
          supportImage j X Y := by rw [include_liftChain]
    _ ↔ _ := (class_iff_intrinsic h _).trans
      (intrinsic_iff_mem_image h j _ (isCycle_liftChain j X c hc hcycle))

/-- The geometric conclusion of the registered Hodge problem is exactly the existence
of a small algebraic support carrying the given rational singular homology class. -/
theorem target_conclusion_iff_image {n : ℕ} (k : ℕ) (X : Set (HSpace n))
    (c : Chain (2 * k) (HSpace n)) (hc : ChainIn X c) (hcycle : IsCycle c) :
    (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
      ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) ↔
    ∃ (Y : Set (HSpace n)) (h : Y ⊆ X), SmallSupport n k Y ∧
      supportedClass (2 * k) X c hc hcycle ∈ LinearMap.range (homologyInclusion (2 * k) h).hom := by
  constructor
  · rintro ⟨Y, h, hsmall, hrep⟩
    exact ⟨Y, h, hsmall, (fixed_support_iff h (2 * k) c hc hcycle).mp hrep⟩
  · rintro ⟨Y, h, hsmall, himage⟩
    exact ⟨Y, h, hsmall, (fixed_support_iff h (2 * k) c hc hcycle).mpr himage⟩

end W863HomologyImage
