import Mathlib

open Finset

namespace Erdos19Packing

/-- To color a hereditary class it suffices to extend a coloring across
a minimum-cardinality member of the family. -/
theorem color_of_min_deletion_extension {n : ℕ}
    (P : Finset (Finset (Fin n)) → Prop) (positive : 0 < n)
    (hereditary : ∀ {S K}, S ⊆ K → P K → P S)
    (extend : ∀ (K : Finset (Finset (Fin n))) (x : Finset (Fin n))
      (c : Finset (Fin n) → Fin n), P K → x ∈ K →
      (∀ A ∈ K, x.card ≤ A.card) →
      (∀ A ∈ K, ∀ B ∈ K, A ≠ x → B ≠ x → A ≠ B → c A = c B → Disjoint A B) →
      ∃ d : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → d A ≠ d B)
    (K : Finset (Finset (Fin n))) (good : P K) :
    ∃ d : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → d A ≠ d B := by
  classical
  revert good
  refine Finset.strongInductionOn K ?_
  intro F ih good
  by_cases empty : F = ∅
  · subst F
    exact ⟨fun A => False.elim (notMem_empty _ A.property),
      fun A => False.elim (notMem_empty _ A.property)⟩
  obtain ⟨x, hx, smallest⟩ := F.exists_min_image Finset.card (nonempty_iff_ne_empty.mpr empty)
  let S := F.erase x
  obtain ⟨prev, correct⟩ := ih S (erase_ssubset hx) (hereditary (erase_subset x F) good)
  let c (A : Finset (Fin n)) : Fin n := if h : A ∈ S then prev ⟨A,h⟩ else ⟨0,positive⟩
  apply extend F x c good hx smallest
  intro A hA B hB ax bx ne eqn
  have aS : A ∈ S := mem_erase.mpr ⟨ax, hA⟩
  have bS : B ∈ S := mem_erase.mpr ⟨bx, hB⟩
  by_contra meet
  have diff : (⟨A,aS⟩ : S) ≠ ⟨B,bS⟩ := fun h => ne (congrArg Subtype.val h)
  apply correct ⟨A,aS⟩ ⟨B,bS⟩ diff (not_disjoint_iff_nonempty_inter.mp meet)
  simpa only [c, dif_pos aS, dif_pos bS] using eqn

end Erdos19Packing
