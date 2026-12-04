import C4AnchorCapacity

/-! Exact type and axiom check for the strict square anchor-capacity bound. -/

open Erdos159Research

example {α β : Type*} [DecidableEq α] [DecidableEq β]
    (B : Finset β) (T : Finset α) (S : β → Finset α) (r : ℕ)
    (hr : 2 ≤ r)
    (hsub : ∀ b ∈ B, S b ⊆ T)
    (hsize : ∀ b ∈ B, r ≤ (S b).card)
    (hlinear : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → (S b ∩ S c).card ≤ 1)
    (hsmall : T.card < r ^ 2) : B.card ≤ T.card :=
  linear_support_card_le_of_card_lt_sq B T S r hr hsub hsize hlinear hsmall

-- The smallest permitted value of `r` is part of the same statement.
example {α β : Type*} [DecidableEq α] [DecidableEq β]
    (B : Finset β) (T : Finset α) (S : β → Finset α)
    (hsub : ∀ b ∈ B, S b ⊆ T)
    (hsize : ∀ b ∈ B, 2 ≤ (S b).card)
    (hlinear : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → (S b ∩ S c).card ≤ 1)
    (hsmall : T.card < 4) : B.card ≤ T.card := by
  exact linear_support_card_le_of_card_lt_sq B T S 2 (by norm_num)
    hsub hsize hlinear (by simpa using hsmall)

#print axioms Erdos159Research.linear_support_erase_pairwiseDisjoint
#print axioms Erdos159Research.linear_support_point_capacity
#print axioms Erdos159Research.linear_support_point_degree_le
#print axioms Erdos159Research.sum_support_card_eq_sum_fiber_card
#print axioms Erdos159Research.linear_support_card_le_of_card_lt_sq
