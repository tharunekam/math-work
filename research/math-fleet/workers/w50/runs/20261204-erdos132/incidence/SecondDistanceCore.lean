import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card

namespace Erdos132.SecondDistanceCore

variable {α : Type*} [DecidableEq α] (R : α → α → Prop) [DecidableRel R]

def arcs (S : Finset α) : Finset (α × α) := S.offDiag.filter fun p => R p.1 p.2

def neighbors (S : Finset α) (v : α) : Finset α := S.filter (R v)

theorem erase_arcs_le (symm : ∀ x y, R x y → R y x) (S : Finset α) (v : α) :
    (arcs R S).card ≤ (arcs R (S.erase v)).card + 2 * (neighbors R S v).card := by
  let N := neighbors R S v
  let L := N.image (fun y => (v, y))
  let M := N.image (fun x => (x, v))
  have sub : arcs R S ⊆ arcs R (S.erase v) ∪ (L ∪ M) := by
    rintro ⟨x, y⟩ hp
    obtain ⟨hpair, hxy⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hpair
    by_cases hxv : x = v
    · subst x
      exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hxy⟩, rfl⟩))
    by_cases hyv : y = v
    · subst y
      exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, symm _ _ hxy⟩, rfl⟩))
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr
      ⟨Finset.mem_erase.mpr ⟨hxv, hx⟩, Finset.mem_erase.mpr ⟨hyv, hy⟩, hne⟩, hxy⟩)
  have hL : L.card ≤ (neighbors R S v).card := Finset.card_image_le
  have hM : M.card ≤ (neighbors R S v).card := Finset.card_image_le
  have h₁ := Finset.card_le_card sub
  have h₂ := Finset.card_union_le (arcs R (S.erase v)) (L ∪ M)
  have h₃ := Finset.card_union_le L M
  omega

theorem neighbor_erase (S : Finset α) {u v : α} (hv : v ∈ S) (h : R u v) :
    (neighbors R (S.erase v) u).card + 1 = (neighbors R S u).card := by
  have eqn : neighbors R (S.erase v) u = (neighbors R S u).erase v := by
    ext x
    simp only [neighbors, Finset.mem_filter, Finset.mem_erase]
    tauto
  rw [eqn]
  exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hv, h⟩)

/-- It suffices to treat induced subgraphs of minimum degree two in which degree-two
vertices form an independent set. The second deletion saves the shared edge. -/
theorem bound_of_core (symm : ∀ x y, R x y → R y x) (S : Finset α)
    (core : ∀ T ⊆ S, (∀ v ∈ T, 2 ≤ (neighbors R T v).card) →
      (∀ u ∈ T, ∀ v ∈ T, u ≠ v → R u v →
        (neighbors R T u).card = 2 → (neighbors R T v).card ≠ 2) →
      (arcs R T).card ≤ 3 * T.card) :
    (arcs R S).card ≤ 3 * S.card := by
  classical
  have bounded (n : ℕ) : ∀ T ⊆ S, T.card = n → (arcs R T).card ≤ 3 * T.card := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T hTS hcard
      by_cases hd : ∀ v ∈ T, 2 ≤ (neighbors R T v).card
      · by_cases hi : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → R u v →
            (neighbors R T u).card = 2 → (neighbors R T v).card ≠ 2
        · exact core T hTS hd hi
        push Not at hi
        obtain ⟨u, hu, v, hv, huv, huvR, hdu, hdv⟩ := hi
        have hve : v ∈ T.erase u := Finset.mem_erase.mpr ⟨Ne.symm huv, hv⟩
        have huCard := Finset.card_erase_add_one hu
        have hvCard := Finset.card_erase_add_one hve
        have step₁ := erase_arcs_le R symm T u
        have step₂ := erase_arcs_le R symm (T.erase u) v
        have hnv := neighbor_erase R T hu (symm _ _ huvR)
        have small := ih ((T.erase u).erase v).card (by omega) ((T.erase u).erase v)
          (fun x hx => hTS (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))) rfl
        omega
      · push Not at hd
        obtain ⟨v, hv, hdeg⟩ := hd
        have step := erase_arcs_le R symm T v
        have size := Finset.card_erase_add_one hv
        have small := ih (T.erase v).card (by omega) (T.erase v)
          (fun _ hx => hTS (Finset.mem_of_mem_erase hx)) rfl
        omega
  exact bounded S.card S (fun _ h => h) rfl

#print axioms bound_of_core
end Erdos132.SecondDistanceCore
