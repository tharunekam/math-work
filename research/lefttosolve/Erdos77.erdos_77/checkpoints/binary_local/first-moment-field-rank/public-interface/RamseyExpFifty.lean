module
public import Mathlib.Analysis.Complex.ExponentialBounds

public section

namespace Erdos77SpencerValues

/-- Fifty decimal places of precision, established with Mathlib’s exact
rational recursion and Lean’s kernel. -/
theorem exp_one_near_fifty :
    |Real.exp 1-271828182845904523536028747135266249775724709369996/(10:ℝ)^50|≤1/(10:ℝ)^50 := by
  apply Real.exp_approx_start
  iterate 44 refine Real.exp_1_approx_succ_eq (by norm_num1; rfl) (by norm_cast) ?_
  refine Real.exp_approx_end' _ (by norm_num1; rfl) _ (by norm_cast) (by simp) ?_
  norm_num1

end Erdos77SpencerValues

#print axioms Erdos77SpencerValues.exp_one_near_fifty
