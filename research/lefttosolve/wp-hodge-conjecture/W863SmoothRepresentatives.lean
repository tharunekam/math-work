import W863SmoothComparison

/-! Smooth representatives give surjectivity onto ordinary rational singular
homology of the subspace, in every degree. -/

namespace W863SmoothComparison

open OMA.S_wp_hodge_conjecture W863SmoothSupport W863SupportClasses
open W863SubtypeChains W863SingularClasses

/-- A continuous prism suffices for surjectivity: its boundary has the
orientation continuous cycle minus smooth representative. -/
theorem comparison_surjective_of_representatives {n : ℕ} (j : ℕ) (X : Set (HSpace n))
    (rep : ∀ c : Chain j (HSpace n), ChainIn X c → IsCycle c →
      ∃ a : Chain j (HSpace n), ChainIn X a ∧ IsSmoothChain a ∧ IsCycle a ∧
        ∃ b : Chain (j+1) (HSpace n), ChainIn X b ∧ boundary j b = c - a) :
    Function.Surjective (comparison j X) := by
  intro q
  obtain ⟨z, hz, hq⟩ := exists_singularClass j q
  have inside : ChainIn X (includeChains j X z) := by
    apply (mem_supportedChains X _).mp
    change includeChains j X z ∈ Finsupp.supported ℚ ℚ _
    rw [← range_includeChains]
    exact ⟨z, rfl⟩
  obtain ⟨a, ha, hs, hcy, b, hb, hba⟩ :=
    rep _ inside ((isCycle_includeChains j X z).2 hz)
  let s : smoothCycles j X := ⟨a, (mem_smoothCycles j X a).mpr ⟨⟨ha, hs⟩, hcy⟩⟩
  obtain ⟨u, hu, _⟩ := (chainIn_iff_existsUnique (j+1) X b).mp hb
  refine ⟨(smoothBoundaries j X).mkQ s, ?_⟩
  rw [comparison_mk, cycleToHomology_apply, ← hq]
  symm
  apply (singularClass_eq_iff j z _ hz _).mpr
  refine ⟨u, includeChains_injective j X ?_⟩
  calc
    includeChains j X (boundary j u) = boundary j (includeChains (j+1) X u) :=
      (DFunLike.congr_fun (boundary_includeChains j X) u).symm
    _ = includeChains j X z - a := by rw [hu, hba]
    _ = includeChains j X (z - intrinsic j X s) := by rw [map_sub, include_intrinsic]

end W863SmoothComparison
