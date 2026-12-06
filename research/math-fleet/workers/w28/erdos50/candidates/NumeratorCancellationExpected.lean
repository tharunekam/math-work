import Mathlib

def W28Expected : Prop :=
  ∀ (a c G : ℕ), 0 < a → a ∣ c * G →
      a / Nat.gcd a c ∣ Nat.gcd a G
