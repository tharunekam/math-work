import OMAStatements.S_oeis_a085807

open scoped BigOperators

/-- Second difference of the line-distance kernel against arbitrary site weights. -/
def W853Expected : Prop :=
  ∀ {order : ℕ} (weights : Fin order → ℝ) (site : Fin order),
    (∑ k : Fin order, |((site.val : ℝ) + 1) - (k.val : ℝ)| * weights k) +
      (∑ k : Fin order, |((site.val : ℝ) - 1) - (k.val : ℝ)| * weights k) -
      2 * (∑ k : Fin order, |(site.val : ℝ) - (k.val : ℝ)| * weights k) =
      2 * weights site
