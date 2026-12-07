import Mathlib

def W28Expected : Prop :=
  ∀ (M : ℕ) (s t : Finset ℕ),
    (∀ p ∈ s, Nat.Prime p ∧ p ≤ M) →
    (∀ p ∈ t, Nat.Prime p ∧ p ≤ M) →
    s ≠ t →
    let d := 2 ^ min (s.erase 2).card (t.erase 2).card
    let a : ℕ := (∏ p ∈ s, (p - 1)) * (∏ p ∈ t, p)
    let b : ℕ := (∏ p ∈ t, (p - 1)) * (∏ p ∈ s, p)
    d + a ≤ b ∨ d + b ≤ a
