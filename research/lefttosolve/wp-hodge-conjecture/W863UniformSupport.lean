import W863HodgeClassImage
import Mathlib.RingTheory.Finiteness.Basic

/-! # A common algebraic support for finite-dimensional families of classes -/

namespace W863UniformSupport

open OMA.S_wp_hodge_conjecture W863SupportClasses W863AlgebraicClasses
open W863HodgeClassImage

/-- All classes in a prescribed finite family admit representatives on a single small
support as soon as each admits such a representative individually. -/
theorem finite_family {n : ℕ} (k : ℕ) (X : Set (HSpace n))
    (s : Finset (Chain (2*k) (HSpace n) ⧸ supportedBoundaries (2*k) X))
    (alg : ∀ q ∈ s, q ∈ algebraicClasses k X) :
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
      ∀ q ∈ s, q ∈ supportImage (2*k) X Y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨Y, sub, small, _⟩ := (mem_algebraicClasses k X 0).mp (algebraicClasses k X).zero_mem
    exact ⟨Y, sub, small, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨A, hAX, hA, hclass⟩ := (mem_algebraicClasses k X a).mp
      (alg a (Finset.mem_insert_self _ _))
    obtain ⟨B, hBX, hB, hclasses⟩ := ih (fun q hq => alg q (Finset.mem_insert_of_mem hq))
    refine ⟨A ∪ B, Set.union_subset hAX hBX, W863CertifiedSupports.smallSupport_union hA hB, ?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | member
    · exact supportImage_mono (2*k) X Set.subset_union_left hclass
    · exact supportImage_mono (2*k) X Set.subset_union_right (hclasses q member)

/-- A finitely generated subspace consists of algebraic classes precisely when
a single admissible support carries the whole subspace. -/
theorem fg_iff_common {n : ℕ} (k : ℕ) (X : Set (HSpace n))
    (D : Submodule ℚ (Chain (2*k) (HSpace n) ⧸ supportedBoundaries (2*k) X))
    (fg : D.FG) :
    D ≤ algebraicClasses k X ↔
      ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧ D ≤ supportImage (2*k) X Y := by
  constructor
  · intro alg
    obtain ⟨s, hs⟩ := fg
    obtain ⟨Y, sub, small, contains⟩ := finite_family k X s (fun q hq =>
      alg (show q ∈ D from hs ▸ Submodule.subset_span hq))
    refine ⟨Y, sub, small, ?_⟩
    rw [← hs, Submodule.span_le]
    exact fun q hq => contains q hq
  · rintro ⟨Y, sub, small, carried⟩ q hq
    exact (mem_algebraicClasses k X q).mpr ⟨Y, sub, small, carried hq⟩

/-- The root is equivalent to a uniform statement for every finite-dimensional family
of classes passing its period tests. The same Y works for all members of each family. -/
theorem registered_iff_uniform :
    (type_of% @OMA.S_wp_hodge_conjecture.main) ↔
      ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → ∀ k : ℕ, k ≤ d →
        ∀ D : Submodule ℚ (Chain (2*k) (HSpace n) ⧸ supportedBoundaries (2*k) X),
          D.FG → D ≤ testedClassImage X d k →
          ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧ D ≤ supportImage (2*k) X Y := by
  rw [registered_iff_class_inclusion]
  constructor
  · intro all n d X hX k hk D fg tested
    exact (fg_iff_common k X D fg).mp (tested.trans (all n d X hX k hk))
  · intro all n d X hX k hk q tested
    let D := Submodule.span ℚ ({q} : Set _)
    have fg : D.FG := Submodule.fg_span_singleton q
    have sub : D ≤ testedClassImage X d k := Submodule.span_le.mpr
      (Set.singleton_subset_iff.mpr tested)
    have alg := (fg_iff_common k X D fg).mpr (all n d X hX k hk D fg sub)
    exact alg (Submodule.subset_span (Set.mem_singleton q))

end W863UniformSupport
