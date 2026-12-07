import Mathlib

/-! Conditional combinatorial lemmas for the two-row ten-coverage exclusion.
The physical incidence and signed kernel arguments are not formalized here. -/
namespace MO364725.Resume.SeventeenTenTwoRows

theorem two_slot_overlap {α : Type*} [DecidableEq α]
    (s t R : Finset α) (hs : s ⊆ R) (ht : t ⊆ R)
    (hR : R.card ≤ 2) (hs2 : 2 ≤ s.card) (ht2 : 2 ≤ t.card) :
    2 ≤ (s ∩ t).card := by
  have hu := Finset.card_le_card (Finset.union_subset hs ht)
  have hc := Finset.card_union_add_card_inter s t
  omega

theorem outside_index_budget {α : Type*} [DecidableEq α]
    (R S U : Finset α) (hR : R ⊆ U) (hS : S ⊆ U)
    (hd : Disjoint R S) (hr : 9 ≤ R.card) (hs : 4 ≤ S.card)
    (hu : U.card ≤ 11) : False := by
  have hcard := Finset.card_le_card (Finset.union_subset hR hS)
  have heq := Finset.card_union_of_disjoint hd
  omega

theorem overlap_of_six_endpoint_rows {α : Type*} [DecidableEq α]
    (s t U : Finset α) (hs : s ⊆ U) (ht : t ⊆ U)
    (hs6 : 6 ≤ s.card) (ht6 : 6 ≤ t.card) (hu : U.card ≤ 11) :
    1 ≤ (s ∩ t).card := by
  have hcard := Finset.card_le_card (Finset.union_subset hs ht)
  have heq := Finset.card_union_add_card_inter s t
  omega

theorem one_coface_forces_both (a b : ℕ)
    (ha : a ≤ 1) (hb : b ≤ 2) (hdeg : 3 ≤ a+b) :
    a = 1 ∧ b = 2 := by omega

theorem remaining_three_row_profile (t l B : ℕ)
    (h : (t = 2 ∧ l = 1 ∧ 5 ≤ B ∧ B ≤ 6) ∨
      (t = 3 ∧ l = 0 ∧ 6 ≤ B ∧ B ≤ 8))
    (h5 : t = 2 → B ≠ 5) (h6 : t = 2 → B ≠ 6) :
    t = 3 ∧ l = 0 ∧ 6 ≤ B ∧ B ≤ 8 := by omega

end MO364725.Resume.SeventeenTenTwoRows
