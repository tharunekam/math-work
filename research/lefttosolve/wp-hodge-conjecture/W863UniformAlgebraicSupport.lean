import W863OrdinaryHodge
import W863ProjectiveBetti
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-! In each fixed degree a single admissible support carries all ordinary
classes carried by any small support. The finiteness comes from the projective
space argument, not from an extra hypothesis in the registered statement. -/

namespace W863UniformAlgebraicSupport

open OMA.S_wp_hodge_conjecture W863SingularClasses W863SingularInclusion
open W863OrdinaryPeriods W863OrdinaryHodge W863HomologySeparation

/-- Take the union of the supports of finitely many ordinary classes. -/
theorem finite_list {n : ℕ} (k : ℕ) (X : Set (HSpace n))
    (S : Finset (rationalHomology (2*k) X)) (hs : ∀ z ∈ S, z ∈ carried k X) :
    ∃ (Y : Set (HSpace n)) (hY : Y ⊆ X), SmallSupport n k Y ∧
      ∀ z ∈ S, z ∈ LinearMap.range (homologyInclusion (2*k) hY).hom := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨Y, hY, small, _⟩ := (mem_carried k X 0).mp (carried k X).zero_mem
    exact ⟨Y, hY, small, fun z hz => (Finset.notMem_empty z hz).elim⟩
  | @insert a S ha ih =>
    obtain ⟨A, hA, smallA, carriesA⟩ := (mem_carried k X a).mp (hs a (Finset.mem_insert_self _ _))
    obtain ⟨B, hB, smallB, carriesB⟩ := ih (fun z hz => hs z (Finset.mem_insert_of_mem hz))
    have sub : A ∪ B ⊆ X := Set.union_subset hA hB
    refine ⟨A ∪ B, sub, W863CertifiedSupports.smallSupport_union smallA smallB, ?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with same | tail
    · subst z
      exact image_mono _ hA Set.subset_union_left sub carriesA
    · exact image_mono _ hB Set.subset_union_right sub (carriesB z tail)

/-- A single Y represents the entire submodule of algebraically supported
classes, regardless of whether the Hodge conjecture holds in this degree. -/
theorem range_eq_carried {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) (k : ℕ) :
    ∃ (Y : Set (HSpace n)) (hY : Y ⊆ X), SmallSupport n k Y ∧
      LinearMap.range (homologyInclusion (2*k) hY).hom = carried k X := by
  classical
  letI : FiniteDimensional ℚ (rationalHomology (2*k) X) := W863ProjectiveBetti.finite hX (2*k)
  obtain ⟨S, gens⟩ := (Submodule.FG.of_finite : (carried k X).FG)
  have hs (z) (hz : z ∈ S) : z ∈ carried k X := by
    rw [← gens]
    exact Submodule.subset_span hz
  obtain ⟨Y, hY, small, all⟩ := finite_list k X S hs
  refine ⟨Y, hY, small, le_antisymm ?_ ?_⟩
  · intro z hz
    exact (mem_carried k X z).mpr ⟨Y, hY, small, hz⟩
  · rw [← gens]
    exact Submodule.span_le.mpr fun z hz => all z hz

/-- The supporting Y is chosen before the ordinary homology class. Its
projective dimension is still at most k, and the image is the actual singular
homology map from the subspace. This remains an equivalence to the open claim. -/
theorem registered_iff_uniform :
    (type_of% @OMA.S_wp_hodge_conjecture.main) ↔
      ∀ (n d : ℕ) (X : Set (HSpace n)) (hX : SmoothProj n d X),
        ∀ k : ℕ, k ≤ d → ∃ (Y : Set (HSpace n)) (hY : Y ⊆ X), SmallSupport n k Y ∧
          ∀ z : rationalHomology (2*k) X,
            (∀ (ω : AmbientForm (HSpace n) (2*k)) (ht : OffDiagonalTest X d k ω),
              ordinaryPeriod hX ht z = 0) →
            z ∈ LinearMap.range (homologyInclusion (2*k) hY).hom := by
  constructor
  · intro claim n d X hX k hk
    obtain ⟨Y, hY, small, range_eq⟩ := range_eq_carried hX k
    refine ⟨Y, hY, small, fun z hz => ?_⟩
    rw [range_eq]
    exact (registered_iff_inclusion.mp claim n d X hX k hk) ((mem_diagonal hX k z).mpr hz)
  · intro uniform
    apply registered_iff.mpr
    intro n d X hX k hk z hz
    obtain ⟨Y, hY, small, all⟩ := uniform n d X hX k hk
    exact ⟨Y, hY, small, all z ((mem_diagonal hX k z).mp hz)⟩

end W863UniformAlgebraicSupport
