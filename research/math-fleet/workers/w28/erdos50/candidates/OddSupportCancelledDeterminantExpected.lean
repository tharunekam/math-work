import Mathlib

def W28Expected : Prop :=
  ∀ (P : ℕ) (s t : Finset ℕ),
    (∀ p ∈ s, Nat.Prime p ∧ p ≠ 2 ∧ p ≤ P) →
    (∀ p ∈ t, Nat.Prime p ∧ p ≠ 2 ∧ p ≤ P) → s ≠ t →
    let ns := ∏ p ∈ s, (p - 1)
    let ds := ∏ p ∈ s, p
    let nt := ∏ p ∈ t, (p - 1)
    let dt := ∏ p ∈ t, p
    let gap := 2 ^ min s.card t.card * Nat.gcd ns ds * Nat.gcd nt dt
    gap + ns * dt ≤ nt * ds ∨ gap + nt * ds ≤ ns * dt
