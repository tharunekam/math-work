import Mathlib

namespace W28ReferenceGap

def factorsMinusOne (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => factorsMinusOne p k * (p k - 1)

def bases (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => bases p k * p k

end W28ReferenceGap

/-- The explicit gap for integer bases at least two, with the determinant
    test on every prefix including the empty one. -/
def W28RankGapExpected : Prop :=
  ∀ (p : ℕ → ℕ), (∀ i, 2 ≤ p i) → Monotone p →
    ∀ (a : ℤ) (b r : ℕ), 0 < b → 0 < r →
      (∀ i ≤ r, (b : ℤ) * W28ReferenceGap.factorsMinusOne p i ≠
        a * W28ReferenceGap.bases p i) →
      1 ≤ |(W28ReferenceGap.factorsMinusOne p r : ℝ) /
          W28ReferenceGap.bases p r - (a : ℝ) / b| *
        ((2*b : ℕ) : ℝ) * (((2*b*r)^(2^r-1) : ℕ) : ℝ)

def W28CompanionExpected : Prop :=
  (∀ n : ℕ, Nat.totient n ∣ n + 1 → Nat.Coprime n (Nat.totient n) ∧ Squarefree n) ∧
  (∀ n : ℕ, 2 < n → Nat.totient n ∣ n + 1 → n % 2 = 1) ∧
  (∀ n p : ℕ, Nat.totient n ∣ n + 1 → Nat.Prime p → p ∣ n → (p - 1) ∣ n + 1) ∧
  (∀ n : ℕ, n < 25 →
    (Nat.totient n ∣ n + 1 ↔ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 15)) ∧
  (∀ n : ℕ, 2 < n → Nat.totient n ∣ n + 1 → 25 * n ≤ 72 * Nat.totient n →
    2 * Nat.totient n = n + 1) ∧
  (∀ m : ℕ, (2 * Nat.totient (3 * m) = 3 * m + 1) ↔
    (4 * Nat.totient m = 3 * m + 1)) ∧
  (∀ n : ℕ, (3 ∣ n ∧ 2 * Nat.totient n = n + 1) ↔
    ∃! m : ℕ, n = 3 * m ∧ 4 * Nat.totient m = 3 * m + 1)

def W28ArithmeticExpected : Prop := W28RankGapExpected ∧ W28CompanionExpected

/-- Independent statement of the localized supremum contraction at zero. -/
def W28LocalizedExpected : Prop :=
  ∀ (density upper error : ℝ → ℝ) (bound coefficient radius : ℝ),
    0 < radius → 0 ≤ coefficient → coefficient < 1 →
    (∀ x : ℝ, 0 < x → 0 ≤ density x ∧ density x ≤ bound) →
    (∀ a : ℝ, 0 < a → ∃ d : ℝ, 0 < d ∧
      ∀ x : ℝ, 0 < x → x < d → |upper x| < a) →
    (∀ a : ℝ, 0 < a → ∃ d : ℝ, 0 < d ∧
      ∀ x : ℝ, 0 < x → x < d → |error x| < a) →
    (∀ x : ℝ, 0 < x → x < radius →
      2 * x ≤ upper x ∧ density x ≤ error x + coefficient * sSup
        {v : ℝ | ∃ u : ℝ, 2 * x ≤ u ∧ u ≤ upper x ∧ v = density u}) →
    ∀ a : ℝ, 0 < a → ∃ d : ℝ, 0 < d ∧
      ∀ x : ℝ, 0 < x → x < d → density x ≤ a

def W28RankCompanionLimitExpected : Prop := W28ArithmeticExpected ∧ W28LocalizedExpected

open scoped BigOperators

def W28OddsTiltExpected : Prop :=
  ∀ (coordinates selected : Finset ℕ), selected ⊆ coordinates →
    (∀ p ∈ coordinates, 2 ≤ p) → ∀ intensity : ℝ, 0 < intensity →
      (∏ p ∈ coordinates, if p ∈ selected then intensity / ((p : ℝ) - 1 + intensity)
        else 1 - intensity / ((p : ℝ) - 1 + intensity)) *
      (∏ p ∈ coordinates, (1 + (intensity - 1) / (p : ℝ))) =
      intensity ^ selected.card *
      (∏ p ∈ coordinates, if p ∈ selected then 1 / (p : ℝ) else 1 - 1 / (p : ℝ))

def W28Expected : Prop := W28RankCompanionLimitExpected ∧ W28OddsTiltExpected
