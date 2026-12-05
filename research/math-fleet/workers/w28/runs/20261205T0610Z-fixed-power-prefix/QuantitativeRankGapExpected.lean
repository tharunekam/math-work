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
def W28Expected : Prop :=
  ∀ (p : ℕ → ℕ), (∀ i, 2 ≤ p i) → Monotone p →
    ∀ (a : ℤ) (b r : ℕ), 0 < b → 0 < r →
      (∀ i ≤ r, (b : ℤ) * W28ReferenceGap.factorsMinusOne p i ≠
        a * W28ReferenceGap.bases p i) →
      1 ≤ |(W28ReferenceGap.factorsMinusOne p r : ℝ) /
          W28ReferenceGap.bases p r - (a : ℝ) / b| *
        ((2*b : ℕ) : ℝ) * (((2*b*r)^(2^r-1) : ℕ) : ℝ)
