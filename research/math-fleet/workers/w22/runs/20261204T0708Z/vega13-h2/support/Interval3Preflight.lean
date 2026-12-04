import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-! Exact finite interval dispatch, including reducible `fin_cases` projections. -/
namespace W22Vega13.RouterPreflight
theorem interval3 (P : Fin 32 → Prop) (p8 : P 8) (p9 : P 9) (p10 : P 10) (p11 : P 11)
    (c : Fin 32) (hi : 8 ≤ c.val ∧ c.val < 12) : P c := by
  fin_cases c
  · exact ((by decide : ¬ (8 ≤ (0 : ℕ) ∧ (0 : ℕ) < 12)) hi).elim
  · exact ((by decide : ¬ (8 ≤ (1 : ℕ) ∧ (1 : ℕ) < 12)) hi).elim
  · exact ((by decide : ¬ (8 ≤ (2 : ℕ) ∧ (2 : ℕ) < 12)) hi).elim
  · exact ((by decide : ¬ (8 ≤ (3 : ℕ) ∧ (3 : ℕ) < 12)) hi).elim
  · exact ((by decide : ¬ (8 ≤ (4 : ℕ) ∧ (4 : ℕ) < 12)) hi).elim
  · exact ((by decide : ¬ (8 ≤ (5 : ℕ) ∧ (5 : ℕ) < 12)) hi).elim
  · exact ((by decide : ¬ (8 ≤ (6 : ℕ) ∧ (6 : ℕ) < 12)) hi).elim
  · exact ((by decide : ¬ (8 ≤ (7 : ℕ) ∧ (7 : ℕ) < 12)) hi).elim
  · exact p8
  · exact p9
  · exact p10
  · exact p11
  · exact ((by decide : ¬ (8 ≤ (12 : ℕ) ∧ (12 : ℕ) < 12)) hi).elim
  · exact ((by decide : ¬ (8 ≤ (13 : ℕ) ∧ (13 : ℕ) < 12)) hi).elim
  · exact ((by decide : ¬ (8 ≤ (14 : ℕ) ∧ (14 : ℕ) < 12)) hi).elim
  · exact ((by decide : ¬ (8 ≤ (15 : ℕ) ∧ (15 : ℕ) < 12)) hi).elim
  · exact ((by decide : ¬ (8 ≤ (16 : ℕ) ∧ (16 : ℕ) < 12)) hi).elim
  · exact ((by decide : ¬ (8 ≤ (17 : ℕ) ∧ (17 : ℕ) < 12)) hi).elim
  · exact ((by decide : ¬ (8 ≤ (18 : ℕ) ∧ (18 : ℕ) < 12)) hi).elim
  · exact ((by decide : ¬ (8 ≤ (19 : ℕ) ∧ (19 : ℕ) < 12)) hi).elim
  · exact ((by decide : ¬ (8 ≤ (20 : ℕ) ∧ (20 : ℕ) < 12)) hi).elim
  · exact ((by decide : ¬ (8 ≤ (21 : ℕ) ∧ (21 : ℕ) < 12)) hi).elim
  · exact ((by decide : ¬ (8 ≤ (22 : ℕ) ∧ (22 : ℕ) < 12)) hi).elim
  · exact ((by decide : ¬ (8 ≤ (23 : ℕ) ∧ (23 : ℕ) < 12)) hi).elim
  · exact ((by decide : ¬ (8 ≤ (24 : ℕ) ∧ (24 : ℕ) < 12)) hi).elim
  · exact ((by decide : ¬ (8 ≤ (25 : ℕ) ∧ (25 : ℕ) < 12)) hi).elim
  · exact ((by decide : ¬ (8 ≤ (26 : ℕ) ∧ (26 : ℕ) < 12)) hi).elim
  · exact ((by decide : ¬ (8 ≤ (27 : ℕ) ∧ (27 : ℕ) < 12)) hi).elim
  · exact ((by decide : ¬ (8 ≤ (28 : ℕ) ∧ (28 : ℕ) < 12)) hi).elim
  · exact ((by decide : ¬ (8 ≤ (29 : ℕ) ∧ (29 : ℕ) < 12)) hi).elim
  · exact ((by decide : ¬ (8 ≤ (30 : ℕ) ∧ (30 : ℕ) < 12)) hi).elim
  · exact ((by decide : ¬ (8 ≤ (31 : ℕ) ∧ (31 : ℕ) < 12)) hi).elim
#print axioms interval3
end W22Vega13.RouterPreflight
