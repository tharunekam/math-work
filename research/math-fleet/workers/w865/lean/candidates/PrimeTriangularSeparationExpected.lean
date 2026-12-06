import OMAStatements.S_oeis_a392775
import Mathlib.Tactic

def W865Expected : Prop :=
  ∀ (q n j k : ℕ), q.Prime → 2 * n ≤ q + 1 → 1 ≤ j → j < k → k ≤ n →
    ¬ q ∣ (k * (k - 1) / 2 - j * (j - 1) / 2)
