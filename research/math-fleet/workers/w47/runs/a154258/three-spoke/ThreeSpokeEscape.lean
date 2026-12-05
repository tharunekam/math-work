import Mathlib

/- Supporting finite-union and exact budget lemmas. No claim of a full
   formalization of the three-spoke theorem or of the Sun root. -/
namespace W47ThreeSpoke

theorem four_event_escape {α : Type*} [DecidableEq α]
    (U A B C D : Finset α)
    (h : A.card + B.card + C.card + D.card < U.card) :
    ∃ x ∈ U, x ∉ A ∧ x ∉ B ∧ x ∉ C ∧ x ∉ D := by
  classical
  by_contra hn
  have hsub : U ⊆ ((A ∪ B) ∪ C) ∪ D := by
    intro x hx
    by_contra hmiss
    simp only [Finset.mem_union, not_or] at hmiss
    exact hn ⟨x, hx, hmiss.1.1.1, hmiss.1.1.2, hmiss.1.2, hmiss.2⟩
  have hU := Finset.card_le_card hsub
  have hAB := Finset.card_union_le A B
  have hABC := Finset.card_union_le (A ∪ B) C
  have hABCD := Finset.card_union_le ((A ∪ B) ∪ C) D
  omega

set_option maxRecDepth 100000 in
theorem singleton256 :
    (9 * 256 * 255 : ℕ)^9 * 8^150 ≥ 13^150 * 150^9 := by decide

set_option maxRecDepth 100000 in
theorem pair256 :
    (2 * 256^2 * (256^2 - 1) : ℕ)^4 * 8^150 ≥ 13^150 * 75^4 := by decide

set_option maxRecDepth 100000 in
theorem triple256 :
    (256^3 * (256^3 - 1) : ℕ) * 8^60 ≥ 13^60 * 60 := by decide

theorem pairLLL256 :
    (2/25 : ℚ) < (1-9/50)^2 * (1/4) * (1-1/4)^2 := by norm_num

theorem tripleLLL256 :
    (1/20 : ℚ) < (1-9/50)^3 * (1/4) * (1-1/4)^3 := by norm_num

#print axioms four_event_escape
#print axioms singleton256
#print axioms pair256
#print axioms triple256
#print axioms pairLLL256
#print axioms tripleLLL256

end W47ThreeSpoke
