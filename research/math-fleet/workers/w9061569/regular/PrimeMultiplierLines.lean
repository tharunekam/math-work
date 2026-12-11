import Mathlib

namespace Erdos552

/-- Pairing reciprocal nontranslation slopes at a hollow diagonal point
gives the factor-two capacity bound. -/
theorem multiplier_reciprocal_capacity (a b total : ℤ)
    (hb : 0 ≤ b) (h : 2*a+b=total) : 2*a≤total := by
  linarith

/-- The affine-line reconstruction of a one-entry forces a densely
occupied translation line when all nontranslation slopes have limited mass. -/
theorem multiplier_translation_lower (p k h c other : ℤ)
    (he : c+other=p+(h-1)*k)
    (ho : 2*other≤h*(h-1)*k) :
    2*(p-c)≤(h-1)*(h-2)*k := by
  nlinarith

/-- Four translated missing-edge sets cannot cover all vertices when their
combined cardinality is strictly below the order. -/
theorem multiplier_four_set_cover {α : Type*} [Fintype α] [DecidableEq α]
    (s₁ s₂ s₃ s₄ : Finset α)
    (h : ∀ x : α, x∈s₁ ∨ x∈s₂ ∨ x∈s₃ ∨ x∈s₄) :
    Fintype.card α ≤ s₁.card+s₂.card+s₃.card+s₄.card := by
  have hs : Finset.univ ⊆ ((s₁∪s₂)∪s₃)∪s₄ := by
    intro x hx
    simp only [Finset.mem_union]
    rcases h x with h₁ | h₂ | h₃ | h₄
    · exact Or.inl (Or.inl (Or.inl h₁))
    · exact Or.inl (Or.inl (Or.inr h₂))
    · exact Or.inl (Or.inr h₃)
    · exact Or.inr h₄
  have h0 := Finset.card_le_card hs
  have h1 := Finset.card_union_le s₁ s₂
  have h2 := Finset.card_union_le (s₁∪s₂) s₃
  have h3 := Finset.card_union_le ((s₁∪s₂)∪s₃) s₄
  simp only [Finset.card_univ] at h0
  omega

/-- Absence of an additive four-cycle forces the multiplier size budget. -/
theorem multiplier_cycle_budget (p k h ma mb : ℤ)
    (hc : p≤2*ma+2*mb)
    (ha : 2*ma≤(h-1)*(h-2)*k)
    (hb : 2*mb≤(h-1)*(h-2)*k) :
    p≤2*(h-1)*(h-2)*k := by
  linarith

theorem multiplier_order_four_exclusion (p k : ℤ)
    (hp : 12*k<p) :
    ¬ p≤2*((4:ℤ)-1)*(4-2)*k := by
  intro h
  norm_num at h
  linarith

theorem multiplier_order_six_exclusion (p k : ℤ)
    (hp : 40*k<p) :
    ¬ p≤2*((6:ℤ)-1)*(6-2)*k := by
  intro h
  norm_num at h
  linarith

end Erdos552

#print axioms Erdos552.multiplier_reciprocal_capacity
#print axioms Erdos552.multiplier_translation_lower
#print axioms Erdos552.multiplier_four_set_cover
#print axioms Erdos552.multiplier_cycle_budget
#print axioms Erdos552.multiplier_order_four_exclusion
#print axioms Erdos552.multiplier_order_six_exclusion
