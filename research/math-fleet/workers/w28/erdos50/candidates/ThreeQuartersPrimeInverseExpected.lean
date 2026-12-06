import FormalConjectures.ErdosProblems.«50»

def W28Expected : Prop :=
  ∀ (H u p : ℕ), p.Prime → ¬ p ∣ u →
    3 * u < 4 * Nat.totient u →
    3 * (u * p) ≤ 4 * Nat.totient (u * p) →
    4 * H * (4 * Nat.totient (u * p) - 3 * (u * p)) ≤ u * p →
    p * p < 12 * H →
    let A := 4 * Nat.totient u
    let K := A - 3 * u
    (A + K - 1) / K = p
