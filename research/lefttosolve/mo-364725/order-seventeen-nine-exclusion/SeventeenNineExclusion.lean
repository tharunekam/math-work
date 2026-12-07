import Mathlib

namespace MO364725.Resume.SeventeenNineExclusion

theorem no_two_triple_pair_cover {α : Type*} [DecidableEq α]
    (I a b : Finset α) (hI : 4 ≤ I.card) (ha : a.card ≤ 3) (hb : b.card ≤ 3)
    (h : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
      (x ∈ a ∧ y ∈ a) ∨ (x ∈ b ∧ y ∈ b)) : False := by
  have exa : ∃ x ∈ I, x ∉ a := by
    by_contra hn
    have hs : I ⊆ a := by
      intro x hx
      by_contra hxa
      exact hn ⟨x, hx, hxa⟩
    have hc := Finset.card_le_card hs
    omega
  have exb : ∃ y ∈ I, y ∉ b := by
    by_contra hn
    have hs : I ⊆ b := by
      intro y hy
      by_contra hyb
      exact hn ⟨y, hy, hyb⟩
    have hc := Finset.card_le_card hs
    omega
  obtain ⟨x, hx, hxa⟩ := exa
  obtain ⟨y, hy, hyb⟩ := exb
  by_cases hxy : x = y
  · subst y
    have hs : I ⊆ {x} := by
      intro z hz
      by_cases hzx : z = x
      · simp [hzx]
      · rcases h x hx z hz (Ne.symm hzx) with h1 | h2
        · exact (hxa h1.1).elim
        · exact (hyb h2.1).elim
    have hc := Finset.card_le_card hs
    simp at hc
    omega
  · rcases h x hx y hy hxy with h1 | h2
    · exact hxa h1.1
    · exact hyb h2.2

theorem two_high_chambers_impossible (a b u i : ℕ)
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hu : u ≤ 4)
    (hi : i ≤ 1) (h : u + i = a + b) : False := by omega

theorem three_row_partition (B A groups : ℕ)
    (hs : A + B = 8) (hg : 2 ≤ groups) (hg' : groups ≤ 3)
    (h2 : groups = 2 → 8 ≤ B) (h3 : groups = 3 → 9 ≤ B) :
    groups = 2 ∧ B = 8 ∧ A = 0 := by omega

theorem four_row_partition (B groups : ℕ)
    (hB : B ≤ 8) (hg : 2 ≤ groups) (hg' : groups ≤ 4)
    (h2 : groups = 2 → 9 ≤ B) (h3 : groups = 3 → 11 ≤ B)
    (h4 : groups = 4 → 12 ≤ B) : False := by omega

theorem exceptional_row_injective_types {C T : Type*} [Fintype C] [Fintype T]
    (f : C → T) (hf : Function.Injective f)
    (hc : 3 ≤ Fintype.card C) (ht : Fintype.card T ≤ 2) : False := by
  have h := Fintype.card_le_of_injective f hf
  omega

end MO364725.Resume.SeventeenNineExclusion
