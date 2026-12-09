module
public import Mathlib.Combinatorics.Additive.Dissociation
public import Mathlib.Data.Real.Basic
@[expose] public section
namespace JSP801
open Finset
open scoped Pointwise
set_option maxHeartbeats 12000
#eval IO.println "starting sign count"

/-- Among 2n distinct real values, one strict sign occurs at least n times:
there is at most one zero and the other 2n-1 entries have two signs. -/
theorem real_threshold_of_positive (n k : ℕ)
    (h : ∀ A : Finset ℝ, n ≤ A.card → (∀ a ∈ A, 0 < a) →
      ∃ B ⊆ A, B.card = k ∧ AddDissociated (B : Set ℝ))
    {A : Finset ℝ} (size : 2*n ≤ A.card) :
    ∃ B ⊆ A, B.card = k ∧ AddDissociated (B : Set ℝ) := by
  classical
  let P := A.filter (0 < ·)
  let N := A.filter (· < 0)
  have coverage : A ⊆ insert 0 (P ∪ N) := by
    intro a ha
    rcases lt_trichotomy a 0 with hn | he | hp
    · exact mem_insert_of_mem (mem_union_right P (mem_filter.mpr ⟨ha,hn⟩))
    · exact mem_insert.mpr (Or.inl he)
    · exact mem_insert_of_mem (mem_union_left N (mem_filter.mpr ⟨ha,hp⟩))
  have cardC := Finset.card_le_card coverage
  have ins := Finset.card_insert_le 0 (P ∪ N)
  have uni := Finset.card_union_le P N
  by_cases p : n ≤ P.card
  · obtain ⟨B,hB,hc,hd⟩ := h P p fun _ hx ↦ (mem_filter.mp hx).2
    exact ⟨B,hB.trans (Finset.filter_subset _ _),hc,hd⟩
  have negCount : n ≤ N.card := by omega
  let M := N.image (fun a ↦ -a)
  have injective : Function.Injective (fun a : ℝ ↦ -a) := neg_injective
  have cardM : M.card = N.card := card_image_of_injective _ injective
  have posM : ∀ a ∈ M, 0<a := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    exact neg_pos.mpr (mem_filter.mp hb).2
  obtain ⟨T,hT,hc,hd⟩ := h M (cardM ▸ negCount) posM
  obtain ⟨B,hB,rfl⟩ := Finset.subset_image_iff.mp hT
  rw [card_image_of_injective _ injective] at hc
  refine ⟨B,hB.trans (filter_subset _ _),hc,?_⟩
  have image_eq : (↑(B.image (fun a ↦ -a)) : Set ℝ) = - (B : Set ℝ) := by
    ext z
    simp
  exact addDissociated_neg.mp (image_eq ▸ hd)

#print axioms real_threshold_of_positive
end JSP801
