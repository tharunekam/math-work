import OMAStatements.S_oeis_a392775
import Mathlib.Tactic

def W865Expected : Prop :=
  ∀ t : ℕ, let x := 2 ^ (201 + 360 * t)
    3 ∣ 4 * x + 1 ∧
    17 ∣ 8 * x + 1 ∧
    3 ∣ 16 * x + 1 ∧
    7 ∣ 6 * x + 1 ∧
    5 ∣ 12 * x + 1 ∧
    61 ∣ 24 * x + 1 ∧
    11 ∣ 5 * x + 1 ∧
    3 ∣ 10 * x + 1 ∧
    7 ∣ 20 * x + 1 ∧
    3 ∣ 7 * x + 1 ∧
    37 ∣ 14 * x + 1 ∧
    3 ∣ 28 * x + 1 ∧
    3 ∣ 8 * x - 1 ∧
    7 ∣ 32 * x - 11 ∧
    3 ∣ 32 * x - 19 ∧
    3 ∣ 8 * x - 7
