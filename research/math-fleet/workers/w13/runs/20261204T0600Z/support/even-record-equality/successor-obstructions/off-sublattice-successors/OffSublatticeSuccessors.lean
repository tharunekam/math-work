import Mathlib

/-! Arithmetic transfer for the off-sublattice successor obstruction.
The analytic argument and the distinct-prime divisor lower bound are separate.
This draft has not yet been compiled at the archived pins. -/

namespace W13OffSublatticeSuccessors

theorem successor_excess_of_lower
    (r k s c : ℕ) (hs : s < k)
    (hattain : r + r.divisors.card = r + k + 2)
    (hlower : 2 ^ c ≤ (r + s).divisors.card)
    (hbudget : k + 2 < s + 2 ^ c) :
    r + s < r + k ∧
      r + r.divisors.card < (r + s) + (r + s).divisors.card := by
  omega

theorem safe_successor_implies_mark_budget
    (r k s c : ℕ)
    (hlower : 2 ^ c ≤ (r + s).divisors.card)
    (hsafe : (r + s) + (r + s).divisors.card ≤ r + k + 2) :
    s + 2 ^ c ≤ k + 2 := by
  omega

theorem all_successors_excess_of_uniform_lower
    (r k c : ℕ)
    (hattain : r + r.divisors.card = r + k + 2)
    (hbudget : k + 2 < 2 ^ c)
    (hlower : ∀ s : ℕ, 0 < s → s < k →
      2 ^ c ≤ (r + s).divisors.card) :
    ∀ s : ℕ, 0 < s → s < k →
      r + s < r + k ∧
        r + r.divisors.card < (r + s) + (r + s).divisors.card := by
  intro s hs hk
  apply successor_excess_of_lower r k s c hk hattain (hlower s hs hk)
  omega

end W13OffSublatticeSuccessors

#print axioms W13OffSublatticeSuccessors.successor_excess_of_lower
#print axioms W13OffSublatticeSuccessors.safe_successor_implies_mark_budget
#print axioms W13OffSublatticeSuccessors.all_successors_excess_of_uniform_lower
