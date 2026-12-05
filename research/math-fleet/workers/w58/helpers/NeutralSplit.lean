import Mathlib

/-! Abstract separator behind the neutral matching antichain theorem.
The alternating-path and cube interpretations are written mathematics. -/

namespace MathFleet.W58.NeutralSplit

theorem split_separator_iff {α : Type*} (r : α → α → Prop)
    (htrans : ∀ {a b c}, r a b → r b c → r a c)
    (A B D : Set α)
    (hAB : Disjoint A B) (hAD : Disjoint A D) (hBD : Disjoint B D) :
    (∃ P Q : Set α, Q ⊆ P ∧ P \ Q = D ∧ A ⊆ Q ∧ Disjoint P B ∧
      ∀ x y, x ∈ P → r x y → y ∈ Q) ↔
    (∀ x ∈ A ∪ D, ∀ y ∈ B ∪ D, ¬ r x y) := by
  constructor
  · rintro ⟨P, Q, hQP, hDiff, hAQ, hPB, hclosed⟩ x hx y hy hxy
    have hDP : D ⊆ P := by
      intro z hz
      rw [← hDiff] at hz
      exact hz.1
    have hDQ : ∀ z ∈ D, z ∉ Q := by
      intro z hz
      rw [← hDiff] at hz
      exact hz.2
    have hxP : x ∈ P := by
      rcases hx with ha | hd
      · exact hQP (hAQ ha)
      · exact hDP hd
    have hyQ := hclosed x y hxP hxy
    rcases hy with hb | hd
    · exact (Set.disjoint_left.mp hPB) (hQP hyQ) hb
    · exact hDQ y hd hyQ
  · intro h
    let Q : Set α := A ∪ {y | ∃ x ∈ A ∪ D, r x y}
    let P : Set α := Q ∪ D
    have hQD : ∀ x ∈ Q, x ∉ D := by
      intro x hx hd
      change x ∈ A ∨ (∃ y ∈ A ∪ D, r y x) at hx
      rcases hx with ha | ⟨y, hy, hyx⟩
      · exact (Set.disjoint_left.mp hAD) ha hd
      · exact h y hy x (Or.inr hd) hyx
    have hQB : ∀ x ∈ Q, x ∉ B := by
      intro x hx hb
      change x ∈ A ∨ (∃ y ∈ A ∪ D, r y x) at hx
      rcases hx with ha | ⟨y, hy, hyx⟩
      · exact (Set.disjoint_left.mp hAB) ha hb
      · exact h y hy x (Or.inl hb) hyx
    refine ⟨P, Q, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      exact Or.inl hx
    · ext x
      change (x ∈ Q ∨ x ∈ D) ∧ x ∉ Q ↔ x ∈ D
      constructor
      · rintro ⟨hx, hn⟩
        rcases hx with hq | hd
        · exact (hn hq).elim
        · exact hd
      · intro hd
        exact ⟨Or.inr hd, fun hq => hQD x hq hd⟩
    · intro x hx
      exact Or.inl hx
    · rw [Set.disjoint_left]
      intro x hx hb
      change x ∈ Q ∨ x ∈ D at hx
      rcases hx with hq | hd
      · exact hQB x hq hb
      · exact (Set.disjoint_left.mp hBD) hb hd
    · intro x y hx hxy
      change x ∈ Q ∨ x ∈ D at hx
      change y ∈ A ∨ (∃ z ∈ A ∪ D, r z y)
      right
      rcases hx with hq | hd
      · change x ∈ A ∨ (∃ z ∈ A ∪ D, r z x) at hq
        rcases hq with ha | ⟨z, hz, hzx⟩
        · exact ⟨x, Or.inl ha, hxy⟩
        · exact ⟨z, hz, htrans hzx hxy⟩
      · exact ⟨x, Or.inr hd, hxy⟩

theorem antichain_chain_budget {α β : Type*} [Fintype α] [Fintype β]
    (r : α → α → Prop) (f : α → β)
    (ha : ∀ x y, r x y → x = y)
    (hc : ∀ x y, f x = f y → r x y ∨ r y x) :
    Fintype.card α ≤ Fintype.card β := by
  apply Fintype.card_le_of_injective f
  intro x y h
  rcases hc x y h with hxy | hyx
  · exact ha x y hxy
  · exact (ha y x hyx).symm

end MathFleet.W58.NeutralSplit

#print axioms MathFleet.W58.NeutralSplit.split_separator_iff
#print axioms MathFleet.W58.NeutralSplit.antichain_chain_budget
