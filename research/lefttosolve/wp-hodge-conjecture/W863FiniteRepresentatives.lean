import W863HomologyImage
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! A fixed finite list of ambient simplices bounds the dimension of ordinary
homology whenever its supported cycles represent all classes. Individual
simplices in the list need not be cycles or even take values in X. -/

namespace W863FiniteRepresentatives

open OMA.S_wp_hodge_conjecture W863SupportClasses W863SubtypeChains
open W863SingularHomology W863SingularClasses W863HomologyImage

variable {E : Type} [TopologicalSpace E]

noncomputable def modelCycles (j : ℕ) (X : Set E) (S : Finset (Simplex j E)) :
    Submodule ℚ (Chain j X) :=
  cycles X j ⊓ (Finsupp.supported ℚ ℚ (S : Set (Simplex j E))).comap (includeChains j X)

/-- Keeping the coefficients on the template list loses no information. -/
noncomputable def coordinates (j : ℕ) (X : Set E) (S : Finset (Simplex j E)) :
    modelCycles j X S →ₗ[ℚ] (↥S → ℚ) where
  toFun u i := includeChains j X u.val i.val
  map_add' u v := by ext i; exact DFunLike.congr_fun (map_add (includeChains j X) u.val v.val) i.val
  map_smul' r u := by ext i; exact DFunLike.congr_fun (map_smul (includeChains j X) r u.val) i.val

theorem coordinates_injective (j : ℕ) (X : Set E) (S : Finset (Simplex j E)) :
    Function.Injective (coordinates j X S) := by
  intro a b eqn
  apply Subtype.ext
  apply includeChains_injective j X
  ext s
  by_cases hs : s ∈ S
  · exact congrFun eqn ⟨s, hs⟩
  · have vanishes (u : modelCycles j X S) : includeChains j X u.val s = 0 :=
      (Finsupp.mem_supported' ℚ _).mp u.property.2 s hs
    exact (vanishes a).trans (vanishes b).symm

noncomputable def classMap (j : ℕ) (X : Set E) (S : Finset (Simplex j E)) :
    modelCycles j X S →ₗ[ℚ] rationalHomology j X :=
  let C := (registeredComplex X).sc j
  let f := (modelCycles j X S).subtype.codRestrict (LinearMap.ker C.g.hom)
    (fun u => (cycle_iff_dFrom j u.val).mp ((mem_cycles u.val).mp u.property.1))
  (homologyIso j X).inv.hom.comp (C.homologyπ.hom.comp (C.moduleCatCyclesIso.inv.hom.comp f))

theorem classMap_apply (j : ℕ) (X : Set E) (S : Finset (Simplex j E))
    (u : modelCycles j X S) :
    classMap j X S u = singularClass j u.val ((mem_cycles u.val).mp u.property.1) := rfl

theorem surjective_of_representatives (j : ℕ) (X : Set E) (S : Finset (Simplex j E))
    (rep : ∀ q : rationalHomology j X, ∃ (c : Chain j E) (hx : ChainIn X c)
      (hc : IsCycle c), c.support ⊆ S ∧ supportedClass j X c hx hc = q) :
    Function.Surjective (classMap j X S) := by
  intro q
  obtain ⟨c, hx, hc, hs, hq⟩ := rep q
  let z := liftChain j X c hx
  have hz : IsCycle z := isCycle_liftChain j X c hx hc
  have mem : z ∈ modelCycles j X S := by
    refine ⟨(mem_cycles z).mpr hz, ?_⟩
    change includeChains j X z ∈ Finsupp.supported ℚ ℚ (S : Set (Simplex j E))
    rw [show includeChains j X z = c from include_liftChain j X c hx]
    exact (Finsupp.mem_supported ℚ c).mpr hs
  exact ⟨⟨z, mem⟩, hq⟩

theorem finite (j : ℕ) (X : Set E) (S : Finset (Simplex j E))
    (rep : ∀ q : rationalHomology j X, ∃ (c : Chain j E) (hx : ChainIn X c)
      (hc : IsCycle c), c.support ⊆ S ∧ supportedClass j X c hx hc = q) :
    FiniteDimensional ℚ (rationalHomology j X) := by
  letI : FiniteDimensional ℚ (modelCycles j X S) :=
    FiniteDimensional.of_injective (coordinates j X S) (coordinates_injective j X S)
  exact FiniteDimensional.of_surjective (classMap j X S) (surjective_of_representatives j X S rep)

end W863FiniteRepresentatives
