import OMAStatements.S_wp_hodge_conjecture

/-!
# Singular chains on a subspace

For the simplices, rational chains and boundary in the registered Hodge
statement, inclusion identifies the chains on a subspace with the ambient
chains supported there. The construction applies to every set in a
topological space.
-/

namespace W863SubtypeChains

open OMA.S_wp_hodge_conjecture

variable {E : Type*} [TopologicalSpace E]

/-- View a simplex in the subspace as an ambient simplex. -/
def includeSimplex (k : ℕ) (X : Set E) (s : Simplex k X) : Simplex k E :=
  ⟨fun t => (s t : E), continuous_subtype_val.comp s.continuous⟩

/-- Lift an ambient simplex whose image lies in the subspace. -/
def liftSimplex (k : ℕ) (X : Set E) (s : Simplex k E) (hs : ∀ t, s t ∈ X) :
    Simplex k X :=
  ⟨fun t => ⟨s t, hs t⟩, s.continuous.subtype_mk hs⟩

theorem include_liftSimplex (k : ℕ) (X : Set E) (s : Simplex k E) (hs : ∀ t, s t ∈ X) :
    includeSimplex k X (liftSimplex k X s hs) = s :=
  ContinuousMap.ext fun _ => rfl

theorem includeSimplex_injective (k : ℕ) (X : Set E) :
    Function.Injective (includeSimplex k X) := by
  intro s u h
  apply ContinuousMap.ext
  intro t
  apply Subtype.ext
  exact DFunLike.congr_fun h t

theorem range_includeSimplex (k : ℕ) (X : Set E) :
    Set.range (includeSimplex k X) = {s : Simplex k E | ∀ t, s t ∈ X} := by
  ext s
  constructor
  · rintro ⟨u, rfl⟩ t
    exact (u t).property
  · intro hs
    exact ⟨liftSimplex k X s hs, include_liftSimplex k X s hs⟩

/-- The rational linear map induced by inclusion of the subspace. -/
noncomputable def includeChains (k : ℕ) (X : Set E) : Chain k X →ₗ[ℚ] Chain k E :=
  Finsupp.lmapDomain ℚ ℚ (includeSimplex k X)

theorem includeChains_single (k : ℕ) (X : Set E) (s : Simplex k X) (q : ℚ) :
    includeChains k X (Finsupp.single s q) = Finsupp.single (includeSimplex k X s) q :=
  Finsupp.mapDomain_single

theorem includeChains_coeff (k : ℕ) (X : Set E) (a : Chain k X) (s : Simplex k X) :
    includeChains k X a (includeSimplex k X s) = a s :=
  Finsupp.mapDomain_apply (includeSimplex_injective k X) a s

theorem includeChains_injective (k : ℕ) (X : Set E) :
    Function.Injective (includeChains k X) :=
  Finsupp.mapDomain_injective (includeSimplex_injective k X)

theorem range_includeChains (k : ℕ) (X : Set E) :
    LinearMap.range (includeChains k X) =
      Finsupp.supported ℚ ℚ {s : Simplex k E | ∀ t, s t ∈ X} := by
  ext c
  change c ∈ Set.range (Finsupp.mapDomain (includeSimplex k X)) ↔ _
  rw [Finsupp.mem_range_mapDomain_iff (includeSimplex k X) (includeSimplex_injective k X) c,
    range_includeSimplex]
  exact (Finsupp.mem_supported' ℚ c).symm

/-- Every supported ambient chain has a unique preimage on the subspace. -/
theorem chainIn_iff_existsUnique (k : ℕ) (X : Set E) (c : Chain k E) :
    ChainIn X c ↔ ∃! a : Chain k X, includeChains k X a = c := by
  have hmem : ChainIn X c ↔ c ∈ LinearMap.range (includeChains k X) := by
    rw [range_includeChains]
    change ChainIn X c ↔ (↑c.support : Set (Simplex k E)) ⊆ {s | ∀ t, s t ∈ X}
    constructor
    · intro hc s hs
      exact hc s (Finsupp.mem_support_iff.mp hs)
    · intro hc s hs
      exact hc (Finsupp.mem_support_iff.mpr hs)
  constructor
  · intro h
    obtain ⟨a, ha⟩ := hmem.mp h
    exact ⟨a, ha, fun b hb => includeChains_injective k X (hb.trans ha.symm)⟩
  · rintro ⟨a, ha, _⟩
    exact hmem.mpr ⟨a, ha⟩

/-- The canonical identification with the supported submodule of ambient chains. -/
noncomputable def subtypeChainEquiv (k : ℕ) (X : Set E) :
    Chain k X ≃ₗ[ℚ] Finsupp.supported ℚ ℚ {s : Simplex k E | ∀ t, s t ∈ X} :=
  (LinearEquiv.ofInjective (includeChains k X) (includeChains_injective k X)).trans
    (LinearEquiv.ofEq _ _ (range_includeChains k X))

theorem subtypeChainEquiv_apply (k : ℕ) (X : Set E) (a : Chain k X) :
    (subtypeChainEquiv k X a : Chain k E) = includeChains k X a := rfl

/-- Restriction reads the ambient coefficient on the underlying simplex. -/
theorem subtypeChainEquiv_symm_coeff (k : ℕ) (X : Set E)
    (c : Finsupp.supported ℚ ℚ {s : Simplex k E | ∀ t, s t ∈ X}) (s : Simplex k X) :
    ((subtypeChainEquiv k X).symm c) s = c.val (includeSimplex k X s) := by
  calc
    _ = includeChains k X ((subtypeChainEquiv k X).symm c) (includeSimplex k X s) :=
      (includeChains_coeff k X _ s).symm
    _ = _ := congrArg (fun u : Finsupp.supported ℚ ℚ {a : Simplex k E | ∀ t, a t ∈ X} =>
      u.val (includeSimplex k X s)) ((subtypeChainEquiv k X).apply_symm_apply c)

theorem includeSimplex_face (k : ℕ) (X : Set E) (s : Simplex (k + 1) X) (i : Fin (k + 2)) :
    includeSimplex k X (simplexFace s i) = simplexFace (includeSimplex (k + 1) X s) i :=
  ContinuousMap.ext fun _ => rfl

/-- Inclusion commutes with the registered alternating face boundary. -/
theorem boundary_includeChains (k : ℕ) (X : Set E) :
    (boundary k).comp (includeChains (k + 1) X) = (includeChains k X).comp (boundary k) := by
  apply Finsupp.lhom_ext
  intro s q
  simp only [LinearMap.comp_apply, includeChains_single, boundary,
    Finsupp.linearCombination_single, map_smul, map_sum, includeSimplex_face]

theorem isCycle_includeChains (k : ℕ) (X : Set E) (a : Chain k X) :
    IsCycle (includeChains k X a) ↔ IsCycle a := by
  cases k with
  | zero => exact Iff.rfl
  | succ k =>
    change boundary k (includeChains (k + 1) X a) = 0 ↔ boundary k a = 0
    have h := DFunLike.congr_fun (boundary_includeChains k X) a
    change boundary k (includeChains (k + 1) X a) = includeChains k X (boundary k a) at h
    rw [h]
    constructor
    · intro hz
      exact includeChains_injective k X (hz.trans (map_zero (includeChains k X)).symm)
    · intro hz
      rw [hz, map_zero]

end W863SubtypeChains
