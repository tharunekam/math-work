import Statement

/-!
Independent source statement for the concrete test case in MathOverflow 516934.
The source explicitly identifies the positive-rational group with the direct
sum of integer prime-exponent coordinates. All values on positive integers
below use Mathlib's literal Möbius function and distinct-prime-factor count.
-/

namespace MO516934Statement

open scoped BigOperators

abbrev PrimeCoordinates := Nat.Primes →₀ ℤ

noncomputable def naturalCoordinates (n : ℕ) : PrimeCoordinates :=
  (n.factorization.mapRange (fun k : ℕ => (k : ℤ)) (by simp)).subtypeDomain Nat.Prime

def HasMobiusExtension (a : ℝ) : Prop :=
  ∃ f : PrimeCoordinates → ℝ, (∀ v, f (-v) = f v) ∧
    (∀ (n : ℕ) (v : Fin n → PrimeCoordinates) (x : Fin n → ℝ),
      0 ≤ ∑ i, ∑ j, x i * f (v j - v i) * x j) ∧
    ∀ n : ℕ, n ≠ 0 → f (naturalCoordinates n) =
      (ArithmeticFunction.moebius n : ℝ) * a ^ ArithmeticFunction.cardDistinctFactors n

def MobiusThreshold : Prop :=
  ∀ a : ℝ, 0 ≤ a → (HasMobiusExtension a ↔ a ≤ 1 / 2)

def FullSourceConclusions : Prop :=
  MO516934.FullChainSufficiencyFalse ∧ MobiusThreshold

end MO516934Statement
