prelude
import Init.Data.Nat.Lemmas

/-!
# Actual binary shifts at the two first relaxed rotation hits

The products in the two certificates are natural numbers. Clearing the positive
denominator gives the strict interval for the original rational Euler cap.
The middle comparison also gives a lower bound of 1.00005 in both cases.
-/

namespace Erdos1052.Prime41LogEnclosures

set_option exponentiation.threshold 5612834

/-- The no-five endpoint lies strictly between 1.00005 and 1.00006 at shift 5612834. -/
theorem endpoint_one :
    2 ^ 5612834 < 41 ^ 1047649 ∧
    100005 * 2 ^ 5612834 < 100000 * 41 ^ 1047649 ∧
    100000 * 41 ^ 1047649 < 100006 * 2 ^ 5612834 := by decide

/-- The factor-five endpoint lies strictly between 1.00005 and 1.00006 at shift 4322561. -/
theorem endpoint_five :
    2 ^ 4322561 < 5 * 41 ^ 806816 ∧
    100005 * 2 ^ 4322561 < 100000 * (5 * 41 ^ 806816) ∧
    100000 * (5 * 41 ^ 806816) < 100006 * 2 ^ 4322561 := by decide

#print axioms endpoint_one
#print axioms endpoint_five

end Erdos1052.Prime41LogEnclosures
