import Mathlib

/-!
Frozen mathematical statement for the second question in MathOverflow 516934.
The source asks whether positivity on all divisibility chains guarantees a
covariance extension to all positive integers. We formalize its negation.
The restriction to strict chains loses no test: repeated values can be grouped
by adding their coefficients. The full covariance condition quantifies over
every finite family of positive integer indices, including repetitions.
-/

namespace MO516934

open scoped BigOperators

def DivisibilityChainPSD (c : ℕ → ℝ) : Prop :=
  ∀ (n : ℕ) (k : Fin n → ℕ), (∀ i, 0 < k i) → StrictMono k →
    (∀ i j, i ≤ j → k i ∣ k j) → ∀ x : Fin n → ℝ,
      0 ≤ ∑ i, ∑ j, x i * c (max (k i) (k j) / min (k i) (k j)) * x j

def HasCovarianceExtension (c : ℕ → ℝ) : Prop :=
  ∃ K : ℕ → ℕ → ℝ,
    (∀ m n, 0 < m → 0 < n → K m n = K n m) ∧
    (∀ n, 0 < n → K n n = 1) ∧
    (∀ m n, 0 < m → 0 < n → m ∣ n → K m n = c (n / m)) ∧
    ∀ (ι : Type) [Fintype ι] (k : ι → ℕ), (∀ i, 0 < k i) → ∀ x : ι → ℝ,
      0 ≤ ∑ i, ∑ j, x i * K (k i) (k j) * x j

def ChainSufficiencyFalse : Prop :=
  ∃ c : ℕ → ℝ, c 1 = 1 ∧ DivisibilityChainPSD c ∧ ¬HasCovarianceExtension c

/-- The original chain condition, including arbitrary repetitions. -/
def AllDivisibilityChainPSD (c : ℕ → ℝ) : Prop :=
  ∀ (n : ℕ) (k : Fin n → ℕ), (∀ i, 0 < k i) →
    (∀ i j, i ≤ j → k i ∣ k j) → ∀ x : Fin n → ℝ,
      0 ≤ ∑ i, ∑ j, x i * c (max (k i) (k j) / min (k i) (k j)) * x j

def FullChainSufficiencyFalse : Prop :=
  ∃ c : ℕ → ℝ, c 1 = 1 ∧ AllDivisibilityChainPSD c ∧ ¬HasCovarianceExtension c

end MO516934
