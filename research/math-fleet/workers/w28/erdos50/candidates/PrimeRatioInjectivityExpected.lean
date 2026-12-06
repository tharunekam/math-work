import Mathlib

def W28Expected : Prop :=
  ∀ (bound : ℕ) (a b : Finset ℕ),
    (∀ p ∈ a, p.Prime ∧ p ≤ bound) → (∀ p ∈ b, p.Prime ∧ p ≤ bound) →
    (∏ p ∈ a, (p-1)) * (∏ q ∈ b, q) = (∏ q ∈ b, (q-1)) * (∏ p ∈ a, p) → a = b
