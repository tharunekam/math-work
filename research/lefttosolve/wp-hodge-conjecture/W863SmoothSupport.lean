import W863HodgeClassImage
import W863SmoothFacePeriod
import W863SingularHomology
import Mathlib.LinearAlgebra.Finsupp.Supported

/-! The smooth chains supported in a fixed set form a subcomplex of the registered
rational chains. The boundary is restricted from the actual alternating face map. -/

namespace W863SmoothSupport

open CategoryTheory
open OMA.S_wp_hodge_conjecture
open W863HodgeClassImage W863SupportClasses W863SingularHomology

/-- A predicate on simplex generators descends along the boundary if all faces
have the next predicate. Working with the span also covers cancellation. -/
theorem boundary_preserves_faces {E : Type*} [TopologicalSpace E] {j : ℕ}
    (P : Set (Simplex (j+1) E)) (Q : Set (Simplex j E))
    (faces : ∀ s ∈ P, ∀ i : Fin (j+2), simplexFace s i ∈ Q) :
    Finsupp.supported ℚ ℚ P ≤ (Finsupp.supported ℚ ℚ Q).comap (boundary j) := by
  rw [Finsupp.supported_eq_span_single ℚ P, Submodule.span_le]
  rintro _ ⟨s, hs, rfl⟩
  change boundary j (Finsupp.single s (1 : ℚ)) ∈ Finsupp.supported ℚ ℚ Q
  rw [boundary, Finsupp.linearCombination_single, one_smul]
  exact Submodule.sum_mem _ fun i _ => Finsupp.single_mem_supported ℚ _ (faces s hs i)

theorem chainIn_boundary {E : Type*} [TopologicalSpace E] {j : ℕ} (X : Set E)
    (b : Chain (j+1) E) (hb : ChainIn X b) : ChainIn X (boundary j b) := by
  apply (mem_supportedChains X _).mp
  exact boundary_preserves_faces {s : Simplex (j+1) E | ∀ t, s t ∈ X}
    {s : Simplex j E | ∀ t, s t ∈ X}
    (fun _ hs i t => hs (_root_.stdSimplex.map i.succAbove t))
    ((mem_supportedChains X b).mpr hb)

theorem smooth_boundary {n j : ℕ} (b : Chain (j+1) (HSpace n)) (hb : IsSmoothChain b) :
    IsSmoothChain (boundary j b) := by
  apply (mem_smoothChains _).mp
  exact boundary_preserves_faces {s : Simplex (j+1) (HSpace n) | IsSmoothSimplex s}
    {s : Simplex j (HSpace n) | IsSmoothSimplex s}
    (fun s hs i => W863SmoothFacePeriod.smooth_face s hs i)
    ((mem_smoothChains b).mpr hb)

variable {n : ℕ}

noncomputable def chains (j : ℕ) (X : Set (HSpace n)) : Submodule ℚ (Chain j (HSpace n)) :=
  supportedChains j X ⊓ smoothChains n j

theorem mem_chains (j : ℕ) (X : Set (HSpace n)) (b : Chain j (HSpace n)) :
    b ∈ chains j X ↔ ChainIn X b ∧ IsSmoothChain b := by
  rw [chains, Submodule.mem_inf, mem_supportedChains, mem_smoothChains]

noncomputable def restrictedD (j : ℕ) (X : Set (HSpace n)) :
    chains (j+1) X →ₗ[ℚ] chains j X :=
  ((boundary j).comp (chains (j+1) X).subtype).codRestrict _ fun b => by
    obtain ⟨hx, hs⟩ := (mem_chains _ X b.val).mp b.property
    exact (mem_chains _ X _).mpr ⟨chainIn_boundary X b.val hx, smooth_boundary b.val hs⟩

theorem restrictedD_apply (j : ℕ) (X : Set (HSpace n)) (b : chains (j+1) X) :
    (restrictedD j X b).val = boundary j b.val := rfl

noncomputable def smoothComplex (X : Set (HSpace n)) : ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  ChainComplex.of (fun j => ModuleCat.of ℚ (chains j X))
    (fun j => ModuleCat.ofHom (restrictedD j X)) (by
      intro j
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro b
      apply Subtype.ext
      exact boundary_boundary j b.val)

noncomputable def smoothCycles (j : ℕ) (X : Set (HSpace n)) : Submodule ℚ (Chain j (HSpace n)) :=
  chains j X ⊓ cycles (HSpace n) j

theorem mem_smoothCycles (j : ℕ) (X : Set (HSpace n)) (c : Chain j (HSpace n)) :
    c ∈ smoothCycles j X ↔ (ChainIn X c ∧ IsSmoothChain c) ∧ IsCycle c := by
  rw [smoothCycles, Submodule.mem_inf, mem_chains, mem_cycles]

/-- Boundaries land in smooth supported cycles, in degree zero as well. -/
noncomputable def boundaryToCycles (j : ℕ) (X : Set (HSpace n)) :
    chains (j+1) X →ₗ[ℚ] smoothCycles j X :=
  ((chains j X).subtype.comp (restrictedD j X)).codRestrict _ fun b =>
    ⟨(restrictedD j X b).property, (mem_cycles _).mpr (isCycle_boundary j b.val)⟩

noncomputable def smoothBoundaries (j : ℕ) (X : Set (HSpace n)) :
    Submodule ℚ (smoothCycles j X) := LinearMap.range (boundaryToCycles j X)

theorem mem_smoothBoundaries (j : ℕ) (X : Set (HSpace n)) (c : smoothCycles j X) :
    c ∈ smoothBoundaries j X ↔ ∃ b : Chain (j+1) (HSpace n),
      ChainIn X b ∧ IsSmoothChain b ∧ boundary j b = c.val := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨hx, hs⟩ := (mem_chains _ X b.val).mp b.property
    exact ⟨b.val, hx, hs, congrArg Subtype.val hb⟩
  · rintro ⟨b, hx, hs, hb⟩
    exact ⟨⟨b, (mem_chains _ X _).mpr ⟨hx, hs⟩⟩, Subtype.ext hb⟩

end W863SmoothSupport
