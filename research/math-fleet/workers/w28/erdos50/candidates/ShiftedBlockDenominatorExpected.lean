import Mathlib

def W28Expected : Prop :=
  ∀ (d k : ℕ), 0 < d → 0 < k → Nat.Prime (k * d + 1) →
    let p := k * d + 1
    let t := 1 + k * (d - Nat.totient d)
    p * (d - Nat.totient d) + Nat.totient d = d * t ∧
      Nat.Coprime p t ∧ 0 < t ∧ t < p
