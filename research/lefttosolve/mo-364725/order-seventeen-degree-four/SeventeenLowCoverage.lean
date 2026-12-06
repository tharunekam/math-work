import Mathlib

/-! Conditional scalar consequences for the remaining order-seventeen degree-four
coverage cases. No geometric incidence theorem is formalized here. -/
namespace MO364725.Resume.SeventeenLowCoverage

theorem exceptional_budget (c e l t h A B H : ℕ)
    (_rows : c+l+t+h = 13) (_extras : A+B+H = 8)
    (_inc : 16 ≤ e) (_slots : e+2*A ≤ 2*c+2*l)
    (_two : B ≤ 3*t) : 3+h ≤ 2*t+H := by omega

theorem ten_coverage_high_profile (l t h H : ℕ)
    (_rows : 10+l+t+h = 13)
    (_high_rows : h > 0 → 3 ≤ H)
    (_high_cap : H ≤ 1)
    (_high_chamber : H > 0 → 3 ≤ t+h) :
    h = 0 ∧ (H > 0 → l = 0 ∧ t = 3 ∧ H = 1) := by omega

theorem ten_coverage_no_high (e l t A B : ℕ)
    (_rows : 10+l+t = 13) (_extras : A+B = 8)
    (_inc : 16 ≤ e) (_slots : e+2*A ≤ 20+2*l)
    (_two : B ≤ 3*t) :
    (t = 2 ∧ l = 1 ∧ 5 ≤ B ∧ B ≤ 6) ∨
    (t = 3 ∧ l = 0 ∧ 6 ≤ B ∧ B ≤ 8) := by omega

theorem seven_coface_endpoint_rows (a b c : ℕ)
    (_a : a ≤ 3) (_b : b ≤ 3) (_c : c ≤ 3)
    (_sum : 7 ≤ a+b+c) :
    8 ≤ (if a = 0 then 0 else if a = 1 then 2 else 3) +
        (if b = 0 then 0 else if b = 1 then 2 else 3) +
        (if c = 0 then 0 else if c = 1 then 2 else 3) := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> simp_all <;> omega

theorem six_coface_saturation (a b c : ℕ)
    (_a : a ≤ 3) (_b : b ≤ 3) (_c : c ≤ 3)
    (_sum : a+b+c = 6)
    (_rows : (if a = 0 then 0 else if a = 1 then 2 else 3) +
        (if b = 0 then 0 else if b = 1 then 2 else 3) +
        (if c = 0 then 0 else if c = 1 then 2 else 3) ≤ 6) :
    (a = 0 ∧ b = 3 ∧ c = 3) ∨
    (a = 3 ∧ b = 0 ∧ c = 3) ∨
    (a = 3 ∧ b = 3 ∧ c = 0) := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> simp_all <;> omega

theorem two_label_overlap {α : Type*} [DecidableEq α]
    (S T E : Finset α) (hs : S ⊆ E) (ht : T ⊆ E)
    (hs2 : 2 ≤ S.card) (ht2 : 2 ≤ T.card) (he : E.card ≤ 3) :
    ∃ x, x ∈ S ∧ x ∈ T := by
  have hu : (S ∪ T).card ≤ E.card :=
    Finset.card_le_card (Finset.union_subset hs ht)
  have hc := Finset.card_union_add_card_inter S T
  have hi : 0 < (S ∩ T).card := by omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hi
  exact ⟨x, Finset.mem_inter.mp hx⟩

end MO364725.Resume.SeventeenLowCoverage
