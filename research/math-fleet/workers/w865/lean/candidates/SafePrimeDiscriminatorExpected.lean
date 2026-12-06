import OMAStatements.S_oeis_a392775
import Mathlib.Tactic

def W865Expected : Prop :=
  ∀ (c : ℤ) (n p q : ℕ), p.Prime → q.Prime → p = 2 * q + 1 →
    2 * n ≤ q + 1 → (c : ZMod p) ≠ 0 → (c : ZMod p) ^ 2 ≠ 1 →
    OMA.S_oeis_a392775.leastModulus c n ≤ p
