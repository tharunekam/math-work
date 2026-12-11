import Mathlib

namespace W57.NarrowQuotient

theorem no_exit_iff (left right theta : ℝ) :
    (¬ (theta < left ∨ right < theta)) ↔ left ≤ theta ∧ theta ≤ right := by
  constructor
  · intro h
    exact ⟨le_of_not_gt (fun hn => h (Or.inl hn)),
      le_of_not_gt (fun hn => h (Or.inr hn))⟩
  · rintro ⟨hl, hr⟩ (h | h)
    · exact (not_lt_of_ge hl) h
    · exact (not_lt_of_ge hr) h

theorem some_no_exit_iff (left right : ℝ) :
    (∃ theta : ℝ, ¬ (theta < left ∨ right < theta)) ↔ left ≤ right := by
  constructor
  · rintro ⟨theta, ht⟩
    obtain ⟨hl, hr⟩ := (no_exit_iff left right theta).mp ht
    exact hl.trans hr
  · intro h
    exact ⟨left, (no_exit_iff left right left).mpr ⟨le_rfl, h⟩⟩

def cover : List (Finset ℕ) → Finset ℕ
  | [] => ∅
  | s :: l => s ∪ cover l

theorem cover_card_le (l : List (Finset ℕ))
    (h : ∀ s ∈ l, s.card ≤ 2) : (cover l).card ≤ 2*l.length := by
  induction l with
  | nil => simp [cover]
  | cons s l ih =>
    have hs : s.card ≤ 2 := h s (by simp)
    have ht : ∀ t ∈ l, t.card ≤ 2 := by
      intro t ht
      exact h t (List.mem_cons_of_mem s ht)
    have hh := ih ht
    have hu := Finset.card_union_le s (cover l)
    simp only [cover, List.length_cons]
    omega

theorem one_small_cover_bound (s : Finset ℕ) (l : List (Finset ℕ))
    (hs : s.card ≤ 1) (h : ∀ t ∈ l, t.card ≤ 2) :
    (cover (s::l)).card ≤ 1+2*l.length := by
  have hh := cover_card_le l h
  have hu := Finset.card_union_le s (cover l)
  simp only [cover]
  omega

theorem sharp_budget (b : ℕ) (s : Finset ℕ) (l : List (Finset ℕ))
    (hb : 3 ≤ b) (hs : s.card ≤ 1) (h : ∀ t ∈ l, t.card ≤ 2)
    (hall : b-2 ≤ (cover (s::l)).card) :
    2+b/2 ≤ l.length+3 := by
  have hc := one_small_cover_bound s l hs h
  omega

end W57.NarrowQuotient
