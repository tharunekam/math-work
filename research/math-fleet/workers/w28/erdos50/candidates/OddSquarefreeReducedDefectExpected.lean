import Mathlib

def W28Expected : Prop :=
  ∀ (r : ℕ) (S : Finset ℕ), Nat.Prime r → r ≠ 2 →
    (∀ p ∈ S, Nat.Prime p ∧ r < p) →
    let d := r * ∏ p ∈ S, p
    let phi := (r - 1) * ∏ p ∈ S, (p - 1)
    let g := Nat.gcd d phi
    g ∣ (∏ p ∈ S, ((p - 1) / 2)) ∧
      r * (2 ^ S.card * g) ≤ d ∧ 2 ^ S.card * g ≤ d - phi
