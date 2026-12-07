import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
Exact factorial inequality asked by Pablo Spiga on MathOverflow, July 13, 2024.
Source: https://mathoverflow.net/questions/474969/inequality-involving-factorials
Prepared in the tharunekam w03 research lane. Standalone kernel verification
does not establish Left to Solve catalog admission or upstream acceptance.
-/

namespace OMA.S_mo_474969

open scoped BigOperators

theorem main : ∀ p a₀ a₁ : ℕ, 2 ≤ p → a₀ ≤ p - 1 → p ≤ a₁ →
    (∏ b ∈ Finset.Icc 1 a₁,
      (((a₀ + b * p).factorial : ℝ) /
        ((a₀.factorial : ℝ) * (b.factorial : ℝ))) ^
      ((a₁.choose b : ℝ) * (1 / (p : ℝ) ^ b) *
        (1 - 1 / (p : ℝ)) ^ (a₁ - b))) ≤
    (((a₀ + a₁ * p).factorial : ℝ) /
      ((a₀.factorial : ℝ) * (a₁.factorial : ℝ))) ^ (1 / (p : ℝ)) := by
  sorry

end OMA.S_mo_474969
