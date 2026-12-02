import Mathlib.NumberTheory.Divisors

namespace PublishedExample

set_option maxRecDepth 2000 in
theorem properDivisorSum325 : (∑ d ∈ (325 : ℕ).properDivisors, d) = 109 := by
  decide

theorem hyperperfect325 : 0 < (3 : ℕ) ∧ 1 < (325 : ℕ) ∧
    325 = 1 + 3 * ((∑ d ∈ (325 : ℕ).properDivisors, d) - 1) := by
  rw [properDivisorSum325]
  decide

#print axioms properDivisorSum325
#print axioms hyperperfect325

end PublishedExample
