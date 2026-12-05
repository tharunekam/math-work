import Structural

namespace Ramsey165.Structural

/-- Cancel the linearized Shearer contributions for an arbitrary independent
batch in a regular graph. The loss identity counts boundary edges of its
union of neighborhoods. All cardinalities may be cast into the rationals. -/
theorem batch_centered_gain {V : Type*} (R : Finset V)
    (r d h internal score slope : ℚ) (c residualScore : V → ℚ)
    (balance : 1-(d+1)*score+d*(d-1)*slope = 0)
    (boundary : ∑ x ∈ R, c x = r*d*(d-1)-d*h-2*internal) :
    r-(r*(d+1)-h)*score + ∑ x ∈ R, (residualScore x-score) =
    h*(score-d*slope)-2*internal*slope +
      ∑ x ∈ R, (residualScore x-score-c x*slope) := by
  conv_rhs => rw [Finset.sum_sub_distrib, ← Finset.sum_mul, boundary]
  apply sub_eq_zero.mp
  calc
    _ = r*(1-(d+1)*score+d*(d-1)*slope) := by ring
    _ = 0 := by rw [balance, mul_zero]

/-- Bound the sum of nonlinear local errors using a uniform bound on
the second finite differences of the degree-score function. -/
theorem batch_remainder {V : Type*} (R : Finset V) (loss localError : V → ℚ)
    (C cap B : ℚ) (hC : 0 ≤ C) (hcap : 0 ≤ cap)
    (bound : ∀ x ∈ R, |localError x| ≤ C*loss x*(loss x-1))
    (loss_nonneg : ∀ x ∈ R, 0 ≤ loss x)
    (maxloss : ∀ x ∈ R, loss x-1 ≤ cap)
    (total : ∑ x ∈ R, loss x ≤ B) :
    |∑ x ∈ R, localError x| ≤ C*cap*B := by
  calc
    _ ≤ ∑ x ∈ R, |localError x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ R, C*loss x*(loss x-1) := Finset.sum_le_sum bound
    _ ≤ ∑ x ∈ R, C*cap*loss x := by
      apply Finset.sum_le_sum
      intro x hx
      have m := mul_le_mul_of_nonneg_left (maxloss x hx) (mul_nonneg hC (loss_nonneg x hx))
      linarith
    _ = C*cap*(∑ x ∈ R, loss x) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left total (mul_nonneg hC hcap)

end Ramsey165.Structural

#print axioms Ramsey165.Structural.batch_centered_gain
#print axioms Ramsey165.Structural.batch_remainder
