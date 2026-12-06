import OMAStatements.S_oeis_a085807
import Mathlib.Data.Real.Basic

def W853Expected : Prop :=
  ∀ (s R Z t : ℝ), 0 ≤ s → 2 * s ≤ 1 → (1 - s) * R ≤ s → 0 < Z →
    2 * R + (1 - 2 * s) ≤ Z → t ≤ s ^ 2 → 2 * R / Z - 2 * s + t ≤ 1 / 4
