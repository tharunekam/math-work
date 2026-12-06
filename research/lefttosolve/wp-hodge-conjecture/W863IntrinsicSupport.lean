import W863SubtypeChains
import W863SupportClasses

/-!
# Representatives on the supporting subspace

An ambient class represented on `Y ⊆ X` has an intrinsic cycle on `Y`.
The chain witnessing equality with the given cycle belongs to `X`;
its boundary is the given chain minus the included representative.
-/

namespace W863IntrinsicSupport

open OMA.S_wp_hodge_conjecture W863SubtypeChains W863SupportClasses

variable {E : Type*} [TopologicalSpace E]

/-- Include a simplex from a smaller subspace into a larger subspace. -/
def subsetSimplex (j : ℕ) {Y X : Set E} (hYX : Y ⊆ X) (s : Simplex j Y) : Simplex j X :=
  liftSimplex j X (includeSimplex j Y s) (fun t => hYX (s t).property)

/-- Push a rational chain along the specified inclusion `Y ⊆ X`. -/
noncomputable def subsetChains (j : ℕ) {Y X : Set E} (hYX : Y ⊆ X) :
    Chain j Y →ₗ[ℚ] Chain j X :=
  Finsupp.lmapDomain ℚ ℚ (subsetSimplex j hYX)

theorem subsetChains_single (j : ℕ) {Y X : Set E} (hYX : Y ⊆ X) (s : Simplex j Y) (q : ℚ) :
    subsetChains j hYX (Finsupp.single s q) = Finsupp.single (subsetSimplex j hYX s) q :=
  Finsupp.mapDomain_single

theorem include_subsetChains (j : ℕ) {Y X : Set E} (hYX : Y ⊆ X) (a : Chain j Y) :
    includeChains j X (subsetChains j hYX a) = includeChains j Y a := by
  have comp : (includeChains j X).comp (subsetChains j hYX) = includeChains j Y := by
    apply Finsupp.lhom_ext
    intro s q
    calc
      _ = includeChains j X (Finsupp.single (subsetSimplex j hYX s) q) :=
        congrArg (includeChains j X) (subsetChains_single j hYX s q)
      _ = Finsupp.single (includeSimplex j Y s) q :=
        (includeChains_single j X _ q).trans (congrArg (fun t => Finsupp.single t q)
          (include_liftSimplex j X (includeSimplex j Y s) (fun t => hYX (s t).property)))
      _ = _ := (includeChains_single j Y s q).symm
  exact DFunLike.congr_fun comp a

private theorem chainIn_include (j : ℕ) (X : Set E) (u : Chain j X) :
    ChainIn X (includeChains j X u) :=
  (chainIn_iff_existsUnique j X _).mpr ⟨u, rfl, fun _ h => includeChains_injective j X h⟩

/-- A class comes from `Y` precisely when its representative differs from
the included cycle on `Y` by the boundary of a chain intrinsic to `X`. -/
theorem class_iff_intrinsic {j : ℕ} {Y X : Set E} (hYX : Y ⊆ X) (z : Chain j X) :
    (supportedBoundaries j X).mkQ (includeChains j X z) ∈ supportImage j X Y ↔
      ∃ u : Chain j Y, IsCycle u ∧
        ∃ v : Chain (j + 1) X, boundary j v = z - subsetChains j hYX u := by
  rw [← representative_iff]
  constructor
  · rintro ⟨a, haY, haCycle, b, hbX, hb⟩
    obtain ⟨u, hu, _⟩ := (chainIn_iff_existsUnique j Y a).mp haY
    obtain ⟨v, hv, _⟩ := (chainIn_iff_existsUnique (j + 1) X b).mp hbX
    subst a
    subst b
    refine ⟨u, (isCycle_includeChains j Y u).mp haCycle, v, ?_⟩
    apply includeChains_injective j X
    calc
      includeChains j X (boundary j v) = boundary j (includeChains (j + 1) X v) :=
        (DFunLike.congr_fun (boundary_includeChains j X) v).symm
      _ = includeChains j X z - includeChains j Y u := hb
      _ = includeChains j X (z - subsetChains j hYX u) := by rw [map_sub, include_subsetChains]
  · rintro ⟨u, hu, v, hv⟩
    refine ⟨includeChains j Y u, chainIn_include j Y u, (isCycle_includeChains j Y u).mpr hu,
      includeChains (j + 1) X v, chainIn_include (j + 1) X v, ?_⟩
    calc
      boundary j (includeChains (j + 1) X v) = includeChains j X (boundary j v) :=
        DFunLike.congr_fun (boundary_includeChains j X) v
      _ = includeChains j X z - includeChains j Y u := by rw [hv, map_sub, include_subsetChains]

/-- The full geometric conclusion of the registered Hodge statement, expressed
using rational chains on the two subspaces themselves. -/
theorem target_conclusion_iff_intrinsic {n : ℕ} (k : ℕ) (X : Set (HSpace n))
    (c : Chain (2 * k) (HSpace n)) (hc : ChainIn X c) :
    (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
      ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) ↔
    ∃ z : Chain (2 * k) X, includeChains (2 * k) X z = c ∧
      ∃ (Y : Set (HSpace n)) (hYX : Y ⊆ X), SmallSupport n k Y ∧
        ∃ u : Chain (2 * k) Y, IsCycle u ∧
          ∃ v : Chain (2 * k + 1) X, boundary (2 * k) v = z - subsetChains (2 * k) hYX u := by
  rw [W863SupportClasses.target_conclusion_iff]
  constructor
  · rintro ⟨Y, hYX, hSmall, hclass⟩
    obtain ⟨z, hz, _⟩ := (chainIn_iff_existsUnique (2 * k) X c).mp hc
    subst c
    exact ⟨z, rfl, Y, hYX, hSmall, (class_iff_intrinsic hYX z).mp hclass⟩
  · rintro ⟨z, hz, Y, hYX, hSmall, h⟩
    subst c
    exact ⟨Y, hYX, hSmall, (class_iff_intrinsic hYX z).mpr h⟩

end W863IntrinsicSupport
