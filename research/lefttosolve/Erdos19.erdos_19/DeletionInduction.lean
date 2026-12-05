import Mathlib

open Finset

namespace Erdos19Packing

/-- A deletion-extension rule on a hereditary class of linear-support
families gives a total coloring. The extension rule receives a total map c
whose provisional value on the newly inserted line is unrestricted. -/
theorem color_of_deletion_extension {n : ℕ}
    (P : Finset (Finset (Fin n)) → Prop) (positive : 0 < n)
    (hereditary : ∀ {S K}, S ⊆ K → P K → P S)
    (extend : ∀ (K : Finset (Finset (Fin n))) (x : Finset (Fin n))
      (c : Finset (Fin n) → Fin n), P K → x ∈ K →
      (∀ A ∈ K, ∀ B ∈ K, A ≠ x → B ≠ x → A ≠ B → c A = c B → Disjoint A B) →
      ∃ d : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → d A ≠ d B)
    (K : Finset (Finset (Fin n))) (good : P K) :
    ∃ d : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → d A ≠ d B := by
  classical
  revert good
  induction K using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨fun A => False.elim (notMem_empty _ A.property),
      fun A => False.elim (notMem_empty _ A.property)⟩
  | @insert x S _ ih =>
    intro good
    have sub : S ⊆ insert x S := fun _ h => mem_insert.mpr (Or.inr h)
    obtain ⟨prev, correct⟩ := ih (hereditary sub good)
    let c (A : Finset (Fin n)) : Fin n := if h : A ∈ S then prev ⟨A,h⟩ else ⟨0,positive⟩
    apply extend (insert x S) x c good (mem_insert_self _ _)
    intro A hA B hB ax bx ne eqn
    have aS := (mem_insert.mp hA).resolve_left ax
    have bS := (mem_insert.mp hB).resolve_left bx
    by_contra meet
    have diff : (⟨A,aS⟩ : S) ≠ ⟨B,bS⟩ := fun h => ne (congrArg Subtype.val h)
    apply correct ⟨A,aS⟩ ⟨B,bS⟩ diff (not_disjoint_iff_nonempty_inter.mp meet)
    simpa only [c, dif_pos aS, dif_pos bS] using eqn

end Erdos19Packing
