import OMAStatements.S_oeis_a392775
import Mathlib.Tactic

def W865Expected : Prop :=
  ∀ (c : ℤ) (a n p : ℕ), p.Prime → n ≤ 2 ^ a → (2 : ZMod p) ≠ 0 →
    ∀ (u : (ZMod p)ˣ), (u : ZMod p) = (c : ZMod p) → orderOf u = 2 ^ a →
      OMA.S_oeis_a392775.leastModulus c n ≤ p
