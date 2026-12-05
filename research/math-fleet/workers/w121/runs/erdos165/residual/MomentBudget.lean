import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace Erdos165.Residual

/-- For the uniform independent-prefix distribution, flow is the second-moment
identity, ordered is the expected ordered edge count of the residual, and cap
is the residual maximum degree bound. -/
theorem variance_degree_step {m next variance ordered cap : ℚ} (hm : 0 < m)
    (flow : m * next = variance + m ^ 2 - m - ordered) :
    m + (variance + (cap * m - ordered)) / m = next + 1 + cap := by
  field_simp [ne_of_gt hm]
  linarith [flow]

/-- The accumulated variance and degree deficiency are exact across levels. -/
theorem moment_telescope (m penalty cost : ℕ → ℚ) (a : ℕ)
    (step : ∀ s < a, m s + penalty s = m (s + 1) + cost s) :
    m 0 + ∑ s ∈ Finset.range a, penalty s = m a + ∑ s ∈ Finset.range a, cost s := by
  induction a with
  | zero => simp
  | succ a ih =>
    have prior := ih (fun s hs => step s (Nat.lt_succ_of_lt hs))
    have last := step a (Nat.lt_succ_self a)
    simp only [Finset.sum_range_succ]
    linarith

end Erdos165.Residual

#print axioms Erdos165.Residual.variance_degree_step
#print axioms Erdos165.Residual.moment_telescope
