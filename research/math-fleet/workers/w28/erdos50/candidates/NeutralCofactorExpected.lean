import Mathlib

def W28Expected : Prop :=
  (∀ n : ℕ, 2 ≤ n → (Nat.Prime n ↔ (n - n.totient)^2 < n)) ∧
  (∀ a b d n : ℕ, Nat.Coprime d n → b * d.totient = a * d →
    b * (d*n).totient + a*d*(n-n.totient) = a*(d*n)) ∧
  (∀ a d n : ℕ, 0 < a → 0 < d → 2 ≤ n →
    ((a*d*(n-n.totient))^2 < a^2*(d*n) ↔ Nat.Prime n ∧ d < n))
